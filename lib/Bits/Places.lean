module

public import Bits.Slots
public import Bits.Range

@[expose] public section

/-! # Which places hold a value?

`v.whereEq x` is the set of all places `i` with `v[i] = x`, found with a few operations on the whole word. Such a set is a word of marks (`Bits.Slots`), so
`∩`, `∪` and `\\` on it take one operation too. Questions about all elements of a vector are questions about these sets:

| Question | Written as |
|---|---|
| is there an `i` with `v[i] = x`? | `!(v.whereEq x).isEmpty` |
| is `v[i] ≥ x` for some `i` other than `j`? | `!((v.whereGE x).erase j).isEmpty` |
| how many hold `x`? | `(v.whereEq x).size` |
| is `v[i] = x ∨ w[i] = y` for all `i`? | `v.whereEq x ∪ w.whereEq y = .univ`, if both take the same number of bits |

`Places.isEmpty_eq_any` and `Places.size_eq_countP` turn them back into `any` and `countP`, for the proofs. -/

/-- A set of numbers below `n`, in the bits `0, s, 2 * s, …` of a word. -/
structure Places (n s : Nat) where
  word : UInt64
  fits : 0 < s ∧ n * s ≤ 64
  marks : Bits.Marks n s (fun i => word.toNat.testBit (i * s) = true) word

namespace Places

open Bits

variable {n s : Nat}

theorem ofMarks {P : Nat → Prop} {m : UInt64} (hs : 0 < s) (h : Marks n s P m) : Marks n s (fun i => m.toNat.testBit (i * s) = true) m :=
  h.congr fun _ hi => (h.mem hs hi).symm

theorem ext_word {p q : Places n s} (h : p.word = q.word) : p = q := by cases p; cases q; cases h; rfl

@[inline] def contains (p : Places n s) (i : UFin n) : Bool := (p.word >>> (i.val * UInt64.ofNat s)) &&& 1 != 0

theorem index_toNat (h : 0 < s ∧ n * s ≤ 64) (i : UFin n) : (i.val * UInt64.ofNat s).toNat = i.toNat * s ∧ i.toNat * s < 64 := by
  have h1 := slot_end (s := s) i.isLt
  have h2 : s ≤ 64 := by omega
  have h3 : i.val.toNat * s < 64 := by omega
  refine ⟨?_, h3⟩
  rw [UInt64.toNat_mul, toNat_small h2, Nat.mod_eq_of_lt (by omega)]; rfl

theorem contains_iff {p : Places n s} {i : UFin n} : p.contains i = p.word.toNat.testBit (i.toNat * s) := by
  obtain ⟨h1, h2⟩ := index_toNat p.fits i
  rw [contains, Bool.eq_iff_iff, bne_iff_ne, ← h1, ← Nat.add_zero (i.val * UInt64.ofNat s).toNat, ← testBit_shrU (by rw [h1]; exact h2)]
  generalize p.word >>> (i.val * UInt64.ofNat s) = w
  rw [Ne, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod, UInt64.toNat_zero, Nat.testBit_zero, decide_eq_true_iff]
  omega

instance : Membership (UFin n) (Places n s) := ⟨fun p i => p.contains i = true⟩
@[inline] instance (i : UFin n) (p : Places n s) : Decidable (i ∈ p) := inferInstanceAs (Decidable (p.contains i = true))

@[simp, grind =] theorem contains_eq_true {p : Places n s} {i : UFin n} : p.contains i = true ↔ i ∈ p := Iff.rfl

theorem mem_iff {p : Places n s} {i : UFin n} : i ∈ p ↔ p.word.toNat.testBit (i.toNat * s) = true := by rw [← contains_eq_true, contains_iff]

/-- A set made of marks. Every operation below is this and a rule for marks. -/
@[inline] def of {P : Nat → Prop} (w : UInt64) (fits : 0 < s ∧ n * s ≤ 64) (h : Marks n s P w) : Places n s := ⟨w, fits, ofMarks fits.1 h⟩

theorem mem_of {P : Nat → Prop} {w : UInt64} {fits} {h : Marks n s P w} {i : UFin n} : i ∈ of w fits h ↔ P i.toNat := by
  rw [mem_iff]; exact h.mem fits.1 i.isLt

theorem num {i : Nat} (fits : 0 < s ∧ n * s ≤ 64) (hi : i < n) : ∃ j : UFin n, j.toNat = i :=
  have := Nat.le_trans (Nat.le_mul_of_pos_right n fits.1) fits.2
  ⟨⟨UInt64.ofNat i, by rw [toNat_small (by omega)]; exact hi⟩, toNat_small (by omega)⟩

/-- Two sets with the same elements are equal. -/
theorem ext {p q : Places n s} (h : ∀ i, i ∈ p ↔ i ∈ q) : p = q :=
  ext_word (p.marks.unique q.marks fun i hi => by
    obtain ⟨j, rfl⟩ := num p.fits hi
    rw [← mem_iff, ← mem_iff]; exact h j)

@[inline] instance : DecidableEq (Places n s) := fun p q => decidable_of_iff (p.word = q.word) ⟨ext_word, congrArg _⟩

/-! ## The operations -/

@[inline] def inter (p q : Places n s) : Places n s := of (p.word &&& q.word) p.fits (p.marks.and p.fits.1 q.marks)
@[inline] def union (p q : Places n s) : Places n s := of (p.word ||| q.word) p.fits (p.marks.or q.marks)
@[inline] def diff (p q : Places n s) : Places n s := of (p.word &&& ~~~q.word) p.fits (p.marks.diff p.fits.1 q.marks)

@[inline] instance : Inter (Places n s) := ⟨inter⟩
@[inline] instance : Union (Places n s) := ⟨union⟩
@[inline] instance : SDiff (Places n s) := ⟨diff⟩

@[simp, grind =] theorem mem_inter {p q : Places n s} {i : UFin n} : i ∈ p ∩ q ↔ i ∈ p ∧ i ∈ q := by
  rw [mem_iff (p := p), mem_iff (p := q)]; exact mem_of (fits := p.fits) (h := p.marks.and p.fits.1 q.marks)
@[simp, grind =] theorem mem_union {p q : Places n s} {i : UFin n} : i ∈ p ∪ q ↔ i ∈ p ∨ i ∈ q := by
  rw [mem_iff (p := p), mem_iff (p := q)]; exact mem_of (fits := p.fits) (h := p.marks.or q.marks)
@[simp, grind =] theorem mem_diff {p q : Places n s} {i : UFin n} : i ∈ p \ q ↔ i ∈ p ∧ ¬ i ∈ q := by
  rw [mem_iff (p := p), mem_iff (p := q)]; exact mem_of (fits := p.fits) (h := p.marks.diff p.fits.1 q.marks)

theorem marks_erase (p : Places n s) (i : UFin n) :
    Marks n s (fun j => p.word.toNat.testBit (j * s) = true ∧ ¬ j = i.toNat) (p.word &&& ~~~((1 : UInt64) <<< (i.val * UInt64.ofNat s))) := by
  obtain ⟨h1, h2⟩ := index_toNat p.fits i
  have := p.marks.diff p.fits.1 (Marks.single i.isLt h2)
  rwa [show UInt64.ofNat (i.val.toNat * s) = i.val * UInt64.ofNat s from UInt64.toNat_inj.mp ((toNat_small (Nat.le_of_lt h2)).trans h1.symm)] at this

/-- All but `i`. -/
@[inline] def erase (p : Places n s) (i : UFin n) : Places n s := of (p.word &&& ~~~((1 : UInt64) <<< (i.val * UInt64.ofNat s))) p.fits (p.marks_erase i)

@[simp, grind =] theorem mem_erase {p : Places n s} {i j : UFin n} : j ∈ p.erase i ↔ j ≠ i ∧ j ∈ p := by
  rw [mem_iff (p := p), Ne, ← UFin.toNat_inj, and_comm]; exact mem_of

/-- All numbers below `n`. -/
@[inline] def univ (fits : 0 < s ∧ n * s ≤ 64 := by decide) : Places n s := of (ones n s) fits (marks_ones fits.1 fits.2)

@[simp, grind =] theorem mem_univ {fits : 0 < s ∧ n * s ≤ 64} {i : UFin n} : (i ∈ univ fits) = True := eq_true (mem_of.mpr trivial)

/-- Marks for the first `k` numbers. -/
@[inline] def firstOnes (n s : Nat) (k : UInt64) : UInt64 :=
  let b := k * UInt64.ofNat s
  if b < 64 then ones n s &&& ((1 <<< b) - 1) else ones n s

theorem marks_firstOnes (fits : 0 < s ∧ n * s ≤ 64) {k : UInt64} (hk : k.toNat ≤ n) : Marks n s (fun i => i < k.toNat) (firstOnes n s k) := by
  have h1 := Nat.mul_le_mul_right s hk
  cases Nat.eq_zero_or_pos n with
  | inl h0 => subst h0; exact ⟨fun j => by simp [firstOnes, ones, low]⟩
  | inr hn =>
  have hs : s ≤ 64 := Nat.le_trans (Nat.le_mul_of_pos_left s hn) fits.2
  have e : (k * UInt64.ofNat s).toNat = k.toNat * s := by rw [UInt64.toNat_mul, toNat_small hs, Nat.mod_eq_of_lt (by omega)]
  have h := marks_ones fits.1 fits.2
  unfold firstOnes
  dsimp only
  split
  · rename_i c
    have c : k.toNat * s < 64 := by rw [← e]; exact UInt64.lt_iff_toNat_lt.mp c
    refine ⟨fun j => ?_⟩
    rw [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true, h.testBit,
      show k * UInt64.ofNat s = UInt64.ofNat (k.toNat * s) from UInt64.toNat_inj.mp (e.trans (toNat_small (by omega)).symm),
      toNat_lowMask c, Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
    constructor
    · rintro ⟨⟨i, hi, rfl, _⟩, h'⟩; exact ⟨i, hi, rfl, Nat.lt_of_mul_lt_mul_right h'⟩
    · rintro ⟨i, hi, rfl, h'⟩; exact ⟨⟨i, hi, rfl, trivial⟩, Nat.mul_lt_mul_of_pos_right h' fits.1⟩
  · rename_i c
    have c : ¬ k.toNat * s < 64 := by rw [← e]; exact fun h => c (UInt64.lt_iff_toNat_lt.mpr h)
    refine h.congr fun i hi => ?_
    have : k.toNat = n := by
      refine Nat.le_antisymm hk (Decidable.byContradiction fun c' => ?_)
      have := slot_end (s := s) (show k.toNat < n by omega)
      omega
    simp only [true_iff]; omega

/-- The numbers of a range. -/
@[inline] def below (r : UFin.Range n) (fits : 0 < s ∧ n * s ≤ 64 := by decide) : Places n s := of (firstOnes n s r.stop) fits (marks_firstOnes fits r.le)

@[simp, grind =] theorem mem_below {r : UFin.Range n} {fits : 0 < s ∧ n * s ≤ 64} {i : UFin n} : i ∈ (below r fits : Places n s) ↔ i.toNat < r.stop.toNat := mem_of

@[inline] def isEmpty (p : Places n s) : Bool := p.word == 0

@[grind =] theorem isEmpty_iff {p : Places n s} : p.isEmpty = true ↔ ∀ i, ¬ i ∈ p := by
  rw [isEmpty, beq_iff_eq, p.marks.eq_zero]
  constructor
  · intro h i; rw [mem_iff]; exact h _ i.isLt
  · intro h i hi
    obtain ⟨j, rfl⟩ := num p.fits hi
    rw [← mem_iff]; exact h j

/-- How many. -/
@[inline] def size (p : Places n s) : Nat := (countBits p.word 0).toNat

/-- The elements, from the smallest on. -/
def toList (p : Places n s) : List (UFin n) := (UFin.upTo n n).toList.filter p.contains

theorem stop_all (fits : 0 < s ∧ n * s ≤ 64) : (UFin.upTo n n).stop.toNat = n :=
  UFin.stop_upTo (by have := Nat.le_trans (Nat.le_mul_of_pos_right n fits.1) fits.2; omega) (Nat.le_refl _)

@[simp, grind =] theorem mem_toList {p : Places n s} {i : UFin n} : i ∈ p.toList ↔ i ∈ p := by
  rw [toList, List.mem_filter, UFin.Range.mem_toList, stop_all p.fits, contains_eq_true]
  exact ⟨And.right, fun h => ⟨i.isLt, h⟩⟩

@[grind =] theorem size_eq {p : Places n s} : p.size = p.toList.length := by
  have : List.range n = (UFin.upTo n n).toList.map UFin.toNat := by rw [UFin.Range.map_toNat_toList, stop_all p.fits]
  rw [size, p.marks.count p.fits.1 p.fits.2, toList, ← List.countP_eq_length_filter, this, List.countP_map]
  exact List.countP_congr fun i _ => by simp [contains_iff]

@[inline] instance {m : Type → Type} [Monad m] : ForIn m (Places n s) (UFin n) :=
  ⟨fun p b f => ForIn.forIn (UFin.upTo n n) b fun i b => if p.contains i then f i b else pure (.yield b)⟩

/-- `for i in p` visits the elements from the smallest on. -/
theorem forIn_eq_forIn_toList {m : Type → Type} {γ : Type} [Monad m] [LawfulMonad m] {p : Places n s} {f : UFin n → γ → m (ForInStep γ)} {b : γ} :
    ForIn.forIn p b f = ForIn.forIn p.toList b f := by
  refine UFin.Range.forIn_eq_forIn_toList.trans ?_
  rw [toList]
  generalize (UFin.upTo n n).toList = l
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    by_cases h : p.contains i
    · rw [List.filter_cons_of_pos h, List.forIn_cons, List.forIn_cons, ite_eq_left h]
      congr 1; funext r; cases r with | done => rfl | yield b => exact ih
    · rw [List.filter_cons_of_neg h, List.forIn_cons, ite_eq_right h, pure_bind]; exact ih

theorem nodup_toList {p : Places n s} : p.toList.Nodup := UFin.Range.nodup_toList.filter _

/-- `!p.isEmpty` is an `any` over a range, for a set of places in it. -/
theorem isEmpty_eq_any {p : Places n s} {r : UFin.Range n} {P : UFin n → Bool} (h : ∀ i, i ∈ p ↔ i.toNat < r.stop.toNat ∧ P i = true) :
    (!p.isEmpty) = r.any P := by
  rw [Bool.eq_iff_iff, UFin.Range.any_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, isEmpty_iff]
  simp only [← h, Classical.not_forall, Classical.not_not]

/-- `size` is a `countP` over a range, for a set of places in it. -/
theorem size_eq_countP {p : Places n s} {r : UFin.Range n} {P : UFin n → Bool} (h : ∀ i, i ∈ p ↔ i.toNat < r.stop.toNat ∧ P i = true) :
    p.size = r.countP P := by
  rw [size_eq, UFin.Range.countP_eq_countP_toList, List.countP_eq_length_filter]
  refine ((List.perm_ext_iff_of_nodup nodup_toList (UFin.Range.nodup_toList.filter _)).mpr fun i => ?_).length_eq
  rw [mem_toList, h, List.mem_filter, UFin.Range.mem_toList]

end Places

namespace PackedVec

open Bits

variable {α : Type} [Bits α] {n : Nat}

theorem slot_eq [Pos α] {v : PackedVec α n} {i : UFin n} : slot v.word (bits α) i.toNat = (field v.word (off α i.val) (bits α)).toNat := by
  have ho := (off_toNat (α := α) i.isLt v.fits).1
  have := slot_end (s := bits α) i.isLt
  have hp : 0 < bits α := Pos.pos
  have := v.fits
  have h64 : (off α i.val).toNat < 64 := by rw [ho]; have : i.toNat = i.val.toNat := rfl; omega
  refine Nat.eq_of_testBit_eq fun b => ?_
  rw [testBit_field h64 (by omega), ho]
  by_cases hb : b < bits α
  · rw [testBit_slot hb]; simp [hb]; rfl
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le slot_lt (Nat.pow_le_pow_right (by decide) (by omega)))]; simp [hb]

/-- The word of element `i`, from its slot. -/
theorem toWord_getElem [Pos α] [Ranked α] {v : PackedVec α n} {i : UFin n} : (toWord v[i]).toNat = min (slot v.word (bits α) i.toNat) (Ranked.card α - 1) := by
  rw [slot_eq]
  exact Ranked.toNat_ofWord _ (by rw [← slot_eq]; exact slot_lt)

theorem fits' [Pos α] (v : PackedVec α n) : 0 < bits α ∧ n * bits α ≤ 64 := ⟨Pos.pos, v.fits⟩

/-! ## Questions about all elements -/

section
variable [Pos α] [Ranked α]

/-- The word of the last value. -/
@[inline] def last (α : Type) [Bits α] [Ranked α] : UInt64 := UInt64.ofNat (Ranked.card α - 1)

theorem toNat_last (α : Type) [Bits α] [Ranked α] : (last α).toNat = Ranked.card α - 1 := by
  have h1 := Ranked.card_le_pow (α := α)
  have h2 : 2 ^ bits α ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) bits_le
  have := Ranked.card_pos (α := α)
  exact UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)

@[inline] def geWord (v : PackedVec α n) (x : α) : UInt64 := geSlots n (bits α) v.word (fill n (bits α) (toWord x))

omit [Ranked α] in
theorem marks_ge (v : PackedVec α n) (x : α) : Marks n (bits α) (fun i => (toWord x).toNat ≤ slot v.word (bits α) i) (v.geWord x) :=
  (marks_geSlots Pos.pos v.fits _ _).congr fun i hi => by rw [slot_fill Pos.pos v.fits (toWord_lt x) hi]

/-- The word that is read back is the last value's if the slot holds a word that is too large, so the last value needs the other comparison. -/
@[inline] def eqWord (v : PackedVec α n) (x : α) : UInt64 :=
  if toWord x = last α then v.geWord x else eqSlots n (bits α) v.word (fill n (bits α) (toWord x))

theorem marks_eq (v : PackedVec α n) (x : α) :
    Marks n (bits α) (fun i => min (slot v.word (bits α) i) (Ranked.card α - 1) = (toWord x).toNat) (v.eqWord x) := by
  have hx := Ranked.toWord_lt_card x
  unfold eqWord
  split
  · rename_i c
    have c : (toWord x).toNat = Ranked.card α - 1 := by rw [c, toNat_last]
    exact (marks_ge v x).congr fun i _ => by omega
  · rename_i c
    have c : (toWord x).toNat ≠ Ranked.card α - 1 := fun e => c (UInt64.toNat_inj.mp (by rw [e, toNat_last]))
    exact (marks_eqSlots Pos.pos v.fits _ _).congr fun i hi => by rw [slot_fill Pos.pos v.fits (toWord_lt x) hi]; omega

/-- The places that hold `x`. -/
@[inline] def whereEq (v : PackedVec α n) (x : α) : Places n (bits α) := .of (v.eqWord x) v.fits' (v.marks_eq x)

@[simp, grind =] theorem mem_whereEq {v : PackedVec α n} {x : α} {i : UFin n} : i ∈ v.whereEq x ↔ v[i] = x := by
  rw [whereEq, Places.mem_of, ← toWord_getElem, UInt64.toNat_inj, toWord_inj]

/-- The places that don't hold `x`. -/
@[inline] def whereNe (v : PackedVec α n) (x : α) : Places n (bits α) := .univ v.fits' \ v.whereEq x

@[simp, grind =] theorem mem_whereNe {v : PackedVec α n} {x : α} {i : UFin n} : i ∈ v.whereNe x ↔ v[i] ≠ x := by simp [whereNe]

variable [LE α] [Ordered α]

/-- The places that hold `x` or more. -/
@[inline] def whereGE (v : PackedVec α n) (x : α) : Places n (bits α) := .of (v.geWord x) v.fits' (v.marks_ge x)

@[simp, grind =] theorem mem_whereGE {v : PackedVec α n} {x : α} {i : UFin n} : i ∈ v.whereGE x ↔ x ≤ v[i] := by
  have hx := Ranked.toWord_lt_card x
  rw [whereGE, Places.mem_of, Ordered.le_iff x v[i], UInt64.le_iff_toNat_le, toWord_getElem]; omega

/-- The places that hold less than `x`. -/
@[inline] def whereLT (v : PackedVec α n) (x : α) : Places n (bits α) := .univ v.fits' \ v.whereGE x

@[simp, grind =] theorem mem_whereLT {v : PackedVec α n} {x : α} {i : UFin n} : i ∈ v.whereLT x ↔ ¬ x ≤ v[i] := by simp [whereLT]

end

end PackedVec
