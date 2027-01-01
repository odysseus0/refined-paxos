module

public import Refine.Relation
public import Refine.Marks

@[expose] public section

/-! # A set as bits

`BitSet place n F`: the bits of the number `n` are the members of `F`, each at its place. The number may be a word, some words or of any length, so one relation does for a row of a matrix and for a state of Paxos.
A `Mask` is a part of it that fits in a word, and answers a question about all its members at once. -/

namespace Refinement
open Relator Bits Bits.Marks Yield

def BitSet {α : Type} (place : α → Nat) (n : Nat) (F : Set α) : Prop := ∀ i, n.testBit i = true ↔ ∃ f ∈ F, place f = i

section
variable {α : Type} {place : α → Nat} (inj : ∀ f g, place f = place g → f = g) {n : Nat} {F : Set α}

theorem BitSet.insert : (Eq ⇒ BitSet place ⇒ BitSet place) (fun f n => n ||| 2 ^ place f) (insert · ·) := by
  rintro f _ rfl n F h i
  rw [Nat.testBit_or, Bool.or_eq_true, h i, Nat.testBit_two_pow, decide_eq_true_eq]
  simp only [Set.mem_insert_iff]; grind

theorem BitSet.lt (h : BitSet place n F) {k : Nat} (hk : ∀ f, place f < k) : n < 2 ^ k := Nat.lt_pow_two_of_testBit _ fun i hi => by
  refine Bool.eq_false_iff.mpr fun e => ?_
  obtain ⟨f, _, rfl⟩ := (h i).mp e; have := hk f; omega

include inj
theorem BitSet.mem (h : BitSet place n F) {f} : n.testBit (place f) = true ↔ f ∈ F := (h _).trans ⟨fun ⟨_, hg, e⟩ => inj _ _ e ▸ hg, fun hf => ⟨f, hf, rfl⟩⟩
/-- The set, read back from the number. -/
theorem BitSet.eq (h : BitSet place n F) : (fun f => n.testBit (place f) = true : Set α) = F := Set.ext fun _ => h.mem inj
theorem BitSet.biUnique : BiUnique (BitSet place) :=
  ⟨fun _ _ _ h h' => Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr ((h i).trans (h' i).symm), fun _ _ _ h h' => Set.ext fun _ => (h.mem inj).symm.trans (h'.mem inj)⟩
end

/-! ## Masks: a set of up to 63 things as a word -/

/-- Bit `i` of `m` says whether `P i`. -/
abbrev Mask {n : Nat} (P : Fin n → Prop) (m : UInt64) : Prop := Marked 1 P m

/-- The first `n` that are not in `m`. -/
@[inline] def compl (m n : UInt64) : UInt64 := part (~~~ m) 0 n

/-- For each member `i` of `m`, the word `s` with bit `k + i` set. -/
@[inline] def insertEach (s k m : UInt64) : Yield UInt64 := .marked m fun bit => .one (s ||| bit <<< k)

section
variable {n : Nat} {P : Fin n → Prop} {s m : UInt64}

theorem Mask.part {k : Nat} (hk : k < 64) (hn : n < 64) (h : ∀ i : Fin n, s.toNat.testBit (k + i) = true ↔ P i) : Mask P (part s (.ofNat k) (.ofNat n)) := by
  have := of_part (w := s) (k := .ofNat k) (n := .ofNat n) (by rwa [toNat_small (Nat.le_of_lt hk)]) (by rwa [toNat_small (Nat.le_of_lt hn)])
  rw [toNat_small (Nat.le_of_lt hk), toNat_small (Nat.le_of_lt hn)] at this
  exact this.congr fun i hi => (h ⟨i, hi⟩).trans ⟨fun h => ⟨hi, h⟩, fun ⟨_, h⟩ => h⟩

/-- **The bits from `k` on are a field of the set**, if its members `p 0, p 1, …` have their places there. -/
theorem BitSet.field {α : Type} {place : α → Nat} (inj : ∀ f g, place f = place g → f = g) {F : Set α} (h : BitSet place s.toNat F) {k : Nat} (hk : k < 64) (hn : n < 64)
    (p : Fin n → α) (hp : ∀ i, place (p i) = k + i) : Mask (fun i => p i ∈ F) (part s (.ofNat k) (.ofNat n)) := .part hk hn fun i => hp i ▸ h.mem inj

theorem Mask.none : Mask (fun _ : Fin n => False) 0 := Marks.zero.congr (by simp)

theorem Mask.compl (hn : n < 64) (hm : Mask P m) : Mask (fun i => ¬ P i) (compl m (.ofNat n)) :=
  Mask.part (k := 0) (by decide) hn fun i => by
    have := hm.mem (by decide) i.isLt
    rw [UInt64.toNat_not, show UInt64.size - 1 - m.toNat = 2 ^ 64 - (m.toNat + 1) from by have : UInt64.size = 2 ^ 64 := rfl; omega, Nat.testBit_two_pow_sub_succ m.toNat_lt]
    simpa [Nat.lt_trans i.isLt hn, ← Bool.not_eq_true] using not_congr this

theorem mem_insertEach {k : Nat} (h : k + n ≤ 64) (hm : Mask P m) {p : Fin n → Nat} (hp : ∀ i, p i = k + i) {u : UInt64} : u ∈ insertEach s (.ofNat k) m ↔ ∃ i, P i ∧ u.toNat = s.toNat ||| 2 ^ p i := by
  rw [insertEach, mem_marked hm (c := 2) rfl]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  rw [hp]
  have hk : k < 64 := by have := i.isLt; omega
  have h1 : 2 ^ (k + i.val) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2 : 2 ^ i.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [mem_one, ← UInt64.toNat_inj, UInt64.toNat_or, UInt64.toNat_shiftLeft, toNat_small (by omega), toNat_pow, show (2 : UInt64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, ← Nat.pow_add, Nat.add_comm i.val, Nat.mod_eq_of_lt h1]

theorem Mask.count (hn : n ≤ 64) (hm : Mask P m) [DecidablePred P] : (countBits m 0).toNat = (List.finRange n).countP (P ·) := by
  classical
  rw [Marks.count (by decide) (by omega) hm, show List.range n = (List.finRange n).map (·.val) from List.ext_getElem (by simp) (by simp), List.countP_map]
  simp [Function.comp_def]

theorem Mask.union {b : Nat} (hb : b ≤ 64) {f : UInt64 → UInt64} {Q : Fin b → Fin n → Prop} (hf : ∀ c : Fin b, Mask (Q c) (f (.ofNat c))) {lo hi : Nat} (hh : hi ≤ b) (hl : lo ≤ 64) :
    Mask (fun i => ∃ c : Fin b, lo ≤ c ∧ c < hi ∧ Q c i) (unionU f (.ofNat hi) (.ofNat lo) 0) := by
  refine (Marks.union (R := fun c i => ∃ hc : c < b, ∃ h, Q ⟨c, hc⟩ ⟨i, h⟩) (fun c _ hc => ?_) zero).congr fun i hn => ?_
  · have hc : c.toNat < hi := toNat_small (Nat.le_trans hh hb) ▸ UInt64.lt_iff_toNat_lt.mp hc
    simpa [show c.toNat < b by omega] using hf ⟨c.toNat, by omega⟩
  · rw [toNat_small hl, toNat_small (Nat.le_trans hh hb)]
    constructor
    · rintro (h | ⟨c, h1, h2, h3, h4, h5⟩)
      · exact h.elim
      · exact ⟨_, ⟨c, h3⟩, h1, h2, h5⟩
    · rintro ⟨_, c, h1, h2, h3⟩; exact .inr ⟨c, h1, h2, c.isLt, hn, h3⟩

theorem mem_upTo_fin {τ : Type} [Flat τ] (hn : n ≤ 64) {g : UInt64 → Yield τ} {t : τ} : t ∈ upTo (.ofNat n) g ↔ ∃ i : Fin n, t ∈ g (.ofNat i) := by
  rw [mem_upTo]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨⟨i.toNat, toNat_small hn ▸ UInt64.lt_iff_toNat_lt.mp hi⟩, by simpa using h⟩
  · rintro ⟨i, h⟩; exact ⟨_, UInt64.lt_iff_toNat_lt.mpr (by rw [toNat_small hn, toNat_small (by omega)]; exact i.isLt), h⟩

theorem allU_fin (hn : n ≤ 64) {p : UInt64 → Bool} : allU p (.ofNat n) 0 = true ↔ ∀ i : Fin n, p (.ofNat i) = true := by
  rw [allU_iff]
  constructor
  · exact fun h i => h _ UInt64.zero_le (UInt64.lt_iff_toNat_lt.mpr (by rw [toNat_small hn, toNat_small (by omega)]; exact i.isLt))
  · exact fun h i _ hi => by simpa using h ⟨i.toNat, toNat_small hn ▸ UInt64.lt_iff_toNat_lt.mp hi⟩
end

end Refinement
