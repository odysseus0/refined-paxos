import Paxos.Bit

/-! # Third idea: ask about all acceptors at once

The votes for a ballot are neighbouring bits of one word. So "who did something in a later ballot", or "who promised and didn't vote in some ballots before", is a few operations on words, and a majority is a count of bits.
The answer is a mask of all who can take a step, and each of its bits makes one. -/

namespace FastPaxos
open Refinement Cslib Relation Bits Bits.Marks Yield

/-! ## The program -/

section
variable (a v b w : UInt64) (s c : UInt64)

@[inline] def votes := part s (w * c) a
@[inline] def promises := part s (w * c + a) a
@[inline] def values := part s (w * c + 2 * a) v
@[inline] def isOpen := part s (w * c + 2 * a + v) 1
/-- who voted in one of the ballots from `lo` to `hi - 1` -/
@[inline] def voted (s lo hi : UInt64) := unionU (fun c => votes a w s c) hi lo 0
/-- who did something there -/
@[inline] def busy (s lo hi : UInt64) := unionU (fun c => votes a w s c ||| promises a w s c) hi lo 0
/-- who promised ballot `c`, without a vote in the ballots from `lo` to `c - 1` -/
@[inline] def free (s c lo : UInt64) := promises a w s c &&& ~~~ voted a w s lo c
@[inline] def major (m : UInt64) : Bool := a / 2 < countBits m 0

/-- For each ballot `c`, in this order: prepare, promise, propose any value, propose the value of ballot `d`, accept. -/
@[inline] def nextWord (s : UInt64) : Yield UInt64 :=
  upTo b fun c =>
    insertEach s (w * c + 2 * a + v) (compl (isOpen a v w s c) 1) ++
    .when (isOpen a v w s c != 0) (insertEach s (w * c + a) (compl (busy a w s c b) a)) ++
    .when (values a v w s c == 0) (
      .when (major a (free a w s c 0)) (insertEach s (w * c + 2 * a) (compl 0 v)) ++
      upTo c fun d => .when (major a (free a w s c (d + 1)) && free a w s c (d + 1) &&& votes a w s d != 0) (insertEach s (w * c + 2 * a) (values a v w s d))) ++
    .when (values a v w s c != 0) (insertEach s (w * c) (compl (busy a w s (c + 1) b ||| votes a w s c) a))

/-- Whether any two ballots with a majority of votes have a value in common. -/
@[inline] def safeWord (s : UInt64) : Bool :=
  allU (fun c => !major a (votes a w s c) || allU (fun d => !major a (votes a w s d) || values a v w s c &&& values a v w s d != 0) b 0) b 0

@[inline] def word : Program UInt64 := ⟨0, nextWord a v b w, safeWord a v b w⟩
end

/-! ## Its masks are the facts -/

section
variable {A V B : Nat} (z : width A V * B ≤ 64) {F : Set (Fact A V B)} {s : UInt64} (h : BitSet place s.toNat F)
local notation "a" => UInt64.ofNat A
local notation "v" => UInt64.ofNat V
local notation "b" => UInt64.ofNat B
local notation "w" => UInt64.ofNat (width A V)
local notation "#" => fun c => UInt64.ofNat (Fin.val c)

/-- Where a mask starts: the same number as in `place`. -/
theorem at_nat {n : Nat} : 2 * UInt64.ofNat n = .ofNat (2 * n) ∧ UInt64.ofNat n + 1 = .ofNat (n + 1) := by simp
theorem at_nat₂ {m n : Nat} : UInt64.ofNat m * .ofNat n = .ofNat (m * n) ∧ UInt64.ofNat m + .ofNat n = .ofNat (m + n) := by simp

include z in
theorem fits (c : Fin B) : (2 * A + V + 1) * c + (2 * A + V + 1) ≤ 64 := Nat.le_trans (Nat.mul_succ .. ▸ Nat.mul_le_mul_left (width A V) c.isLt) z

include z in
theorem few : B ≤ 64 := Nat.le_trans (Nat.le_mul_of_pos_left B (Nat.succ_pos _)) z

include z h

theorem mask_votes (c : Fin B) : Mask (fun i => .voted i c ∈ F) (votes a w s (.ofNat c)) := by
  have := fits z c
  simp only [votes, at_nat₂]; exact h.field place_inj (by simp only [width]; omega) (by omega) (.voted · c) fun i => rfl
theorem mask_promises (c : Fin B) : Mask (fun i => .promised i c ∈ F) (promises a w s (.ofNat c)) := by
  have := fits z c
  simp only [promises, at_nat₂]; exact h.field place_inj (by simp only [width]; omega) (by omega) (.promised · c) fun i => (Nat.add_assoc ..).symm
theorem mask_values (c : Fin B) : Mask (fun x => .proposed c x ∈ F) (values a v w s (.ofNat c)) := by
  have := fits z c
  simp only [values, at_nat, at_nat₂]; exact h.field place_inj (by simp only [width]; omega) (by omega) (.proposed c ·) fun i => (Nat.add_assoc ..).symm
theorem mask_open (c : Fin B) : Mask (fun _ : Fin 1 => .opened c ∈ F) (isOpen a v w s (.ofNat c)) := by
  have := fits z c
  simp only [isOpen, at_nat, at_nat₂]; exact h.field (n := 1) place_inj (by simp only [width]; omega) (by omega) (fun _ => .opened c) fun i => by rw [Fin.fin_one_eq_zero i, Nat.add_assoc (_ * _)]; rfl

omit h in
theorem major_iff (c : Fin B) {P : Fin A → Prop} {m} (hm : Mask P m) : major a m = true ↔ Majority P := by
  classical
  have := fits z c
  rw [major, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, toNat_small (by omega), hm.count (by omega), show (2 : UInt64).toNat = 2 from rfl]
  exact (by omega : ∀ n, A / 2 < n ↔ A < 2 * n) _

theorem mask_busy {n : Nat} (hn : n ≤ 64) : Mask (fun i => ¬ Idle F i n) (busy a w s (.ofNat n) b) :=
  (Mask.union (few z) (fun c => (mask_votes z h c).or (mask_promises z h c)) (Nat.le_refl B) hn).congr fun i => by simp only [Idle]; grind

theorem mask_free (c : Fin B) {n : Nat} (hn : n ≤ 64) : Mask (Free F c n) (free a w s (.ofNat c) (.ofNat n)) :=
  ((mask_promises z h c).diff (by decide) (Mask.union (few z) (mask_votes z h) (Nat.le_of_lt c.isLt) hn)).congr fun i => by simp only [Free]; grind

theorem next_word (u : UInt64) : u ∈ nextWord a v b w s ↔ ∃ μ, μ.fact ∉ F ∧ Can F μ ∧ u.toNat = s.toNat ||| 2 ^ place μ.fact := by
  have hB := few z
  have room (c : Fin B) : width A V * c + 2 * A + V + 1 ≤ 64 := by have := fits z c; simp only [width]; omega
  have prepare (c : Fin B) : u ∈ insertEach s (.ofNat (width A V * c + 2 * A + V)) (compl (isOpen a v w s (.ofNat c)) 1) ↔ .opened c ∉ F ∧ u.toNat = s.toNat ||| 2 ^ place (Fact.opened c : Fact A V B) :=
    (mem_insertEach (by have := room c; omega) ((mask_open z h c).compl (by decide)) (p := fun _ => place (Fact.opened c : Fact A V B)) fun i => by rw [Fin.fin_one_eq_zero i, Nat.add_assoc (_ * _)]; rfl).trans (by simp)
  have promise (c : Fin B) : u ∈ insertEach s (.ofNat (width A V * c + A)) (compl (busy a w s (.ofNat c) b) a) ↔ ∃ i, Idle F i c ∧ u.toNat = s.toNat ||| 2 ^ place (Fact.promised i c : Fact A V B) :=
    (mem_insertEach (by have := room c; omega) ((mask_busy z h (by omega)).compl (by have := fits z c; omega)) (p := fun i => place (Fact.promised i c : Fact A V B)) fun i => (Nat.add_assoc ..).symm).trans (by simp)
  have propose (c : Fin B) {P m} (hm : Mask P m) : u ∈ insertEach s (.ofNat (width A V * c + 2 * A)) m ↔ ∃ x, P x ∧ u.toNat = s.toNat ||| 2 ^ place (Fact.proposed c x : Fact A V B) :=
    mem_insertEach (by have := room c; omega) hm fun i => (Nat.add_assoc ..).symm
  have accept (c : Fin B) : u ∈ insertEach s (.ofNat (width A V * c)) (compl (busy a w s (.ofNat (c + 1)) b ||| votes a w s (.ofNat c)) a) ↔
      ∃ i, (Idle F i (c + 1) ∧ .voted i c ∉ F) ∧ u.toNat = s.toNat ||| 2 ^ place (Fact.voted i c : Fact A V B) :=
    (mem_insertEach (by have := room c; omega) (Mask.compl (by have := fits z c; omega) ((mask_busy z h (n := c + 1) (by omega)).or (mask_votes z h c))) (p := fun i => place (Fact.voted i c : Fact A V B)) fun i => rfl).trans (by simp)
  have copy (c d : Fin B) : ¬ free a w s (.ofNat c) (.ofNat (d + 1)) &&& votes a w s (.ofNat d) = 0 ↔ ∃ i, Free F c (d + 1) i ∧ .voted i d ∈ F := by
    rw [Marked.eq_zero ((mask_free z h c (by omega)).and (by decide) (mask_votes z h d))]; simp
  have closed (c : Fin B) : ¬ isOpen a v w s (.ofNat c) = 0 ↔ .opened c ∈ F := by rw [Marked.eq_zero (mask_open z h c)]; simp
  have fresh (c : Fin B) : values a v w s (.ofNat c) = 0 ↔ ∀ x, .proposed c x ∉ F := Marked.eq_zero (mask_values z h c)
  have maj (c : Fin B) {n : Nat} (hn : n ≤ 64) := major_iff z c (mask_free z h c hn)
  have maj0 (c : Fin B) : major a (free a w s (.ofNat c) 0) = true ↔ Majority (Free F c 0) := maj c (n := 0) (by decide)
  have any (c : Fin B) := propose c (Mask.compl (n := V) (by have := fits z c; omega) .none)
  have below (c : Fin B) {g : UInt64 → Yield UInt64} : u ∈ upTo (.ofNat c) g ↔ ∃ d < c, u ∈ g (.ofNat d) :=
    (mem_upTo_fin (by omega)).trans ⟨fun ⟨d, h⟩ => ⟨⟨d, by omega⟩, d.isLt, h⟩, fun ⟨d, hd, h⟩ => ⟨⟨d, hd⟩, h⟩⟩
  simp only [nextWord, mem_upTo_fin hB, at_nat, at_nat₂, mem_append, mem_when, beq_iff_eq, bne_iff_ne, ne_eq, Bool.and_eq_true, closed, fresh, prepare, promise, accept, propose _ (mask_values z h _), any, maj0, below, copy, maj _ (Nat.le_trans (Fin.is_lt _) hB)]
  constructor
  · rintro ⟨c, ((⟨h1, e⟩ | ⟨h1, i, h2, e⟩) | ⟨h1, ⟨h2, x, -, e⟩ | ⟨d, hd, ⟨h2, h3⟩, x, h4, e⟩⟩) | ⟨h1, i, h2, e⟩⟩
    · exact ⟨.prepare c, h1, trivial, e⟩
    · exact ⟨.promise i c, (h2 c (Nat.le_refl _)).1, ⟨h1, h2⟩, e⟩
    · exact ⟨.propose c x, h1 x, ⟨h1, .inl h2⟩, e⟩
    · exact ⟨.propose c x, h1 x, ⟨h1, .inr ⟨d, hd, h4, h2, h3⟩⟩, e⟩
    · have ⟨x, hx⟩ := Classical.not_forall_not.mp h1; exact ⟨.accept i c x, h2.2, ⟨hx, h2.1⟩, e⟩
  · rintro ⟨c | ⟨i, c⟩ | ⟨c, x⟩ | ⟨i, c, x⟩, hn, hc, e⟩
    · exact ⟨c, .inl (.inl (.inl ⟨hn, e⟩))⟩
    · exact ⟨c, .inl (.inl (.inr ⟨hc.1, i, hc.2, e⟩))⟩
    · exact ⟨c, .inl (.inr ⟨hc.1, hc.2.imp (⟨·, x, id, e⟩) fun ⟨d, hd, h1, h2, h3⟩ => ⟨d, hd, ⟨h2, h3⟩, x, h1, e⟩⟩)⟩
    · exact ⟨c, .inr ⟨fun h => h x hc.1, i, ⟨hc.2, hn⟩, e⟩⟩

theorem safe_word : safeWord a v b w s = true ↔ Safe F := by
  have hB := few z
  have both (c d : Fin B) : values a v w s (.ofNat c) &&& values a v w s (.ofNat d) ≠ 0 ↔ ∃ x, .proposed c x ∈ F ∧ .proposed d x ∈ F := by
    rw [ne_eq, Marked.eq_zero ((mask_values z h c).and (by decide) (mask_values z h d))]; simp
  have m (c : Fin B) := major_iff z c (mask_votes z h c)
  simp only [safeWord, allU_fin hB, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, m, bne_iff_ne, both, Safe]
  exact forall_congr' fun c => ⟨fun H d hc hd => (H.resolve_left (· hc) d).resolve_left (· hd), fun H => Classical.or_iff_not_imp_left.mpr fun hc d => Classical.or_iff_not_imp_left.mpr fun hd => H d (Classical.not_not.mp hc) (Classical.not_not.mp hd)⟩
end

theorem word_right {A V B : Nat} (z : width A V * B ≤ 64) {r} (h : let P := word (.ofNat A) (.ofNat V) (.ofNat B) (.ofNat (width A V)); Verdict P.Reachable P.Good r) :
    Verdict ((paxos Majority).CanReach (init (Fin A) (Fin V) (Fin B))) (Consistent Majority) r := by
  refine answer_of (val := (·.toNat)) (fun _ _ => UInt64.toNat_inj.mp) (fun n h => ⟨.ofNat n, ?_⟩) (by simp [word]) (fun _ _ h => ?_) (fun _ _ h => ?_) h
  · exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) z))
  · exact next_word z h
  · exact safe_word z h

end FastPaxos
