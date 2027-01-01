module

public import Flat.ArrayOps
public import Bits

@[expose] public section

/-! # A set of numbers, with one bit for each number below a bound -/

/-- A set of numbers. It has room for the numbers below `64 * words.size`. -/
structure Bitmap where
  words : FlatArray UInt64
  /-- `2 ^ 38` numbers are enough, and each place is a machine word also where these have 32 bits -/
  small : words.size ≤ 2 ^ 31

namespace Bitmap

@[inline] def place (i : UInt64) : USize := (i >>> 6).toUSize

/-- The empty set, with room for the numbers below `n`, if `n ≤ 2 ^ 37`. -/
def zeros (n : Nat) : Bitmap :=
  if h : n / 64 + 1 ≤ 2 ^ 31 then ⟨.replicate (n / 64 + 1) 0, by rw [FlatArray.size_replicate]; exact h⟩ else ⟨∅, by simp⟩

@[inline] def has (t : @& Bitmap) (i : UInt64) : Bool := (t.words[place i]! >>> (i &&& 63)) &&& 1 != 0
@[inline] def add (t : Bitmap) (i : UInt64) : Bitmap :=
  ⟨t.words.uset! (place i) (t.words[place i]! ||| 1 <<< (i &&& 63)), by rw [FlatArray.uset!_eq, FlatArray.size_set!]; exact t.small⟩

/-- `t` has room for the numbers below `n`. -/
def Room (t : Bitmap) (n : Nat) : Prop := n ≤ 64 * t.words.size

theorem room_zeros {n : Nat} (h : n ≤ 2 ^ 37 - 64) : (zeros n).Room n := by
  unfold zeros Room
  rw [dite_eq_left (by omega)]
  simp only [FlatArray.size_replicate]; omega

@[simp] theorem room_add {t : Bitmap} {i : UInt64} {n : Nat} : (t.add i).Room n ↔ t.Room n := by simp [Room, add]

theorem toNat_place {i : UInt64} {t : Bitmap} {n : Nat} (ht : t.Room n) (h : i.toNat < n) : (place i).toNat = i.toNat / 64 ∧ i.toNat / 64 < t.words.size := by
  unfold Room at ht
  have := t.small
  have h31 : 2 ^ 32 ≤ USize.size := USize.le_size
  have e : (i >>> 6).toNat = i.toNat / 64 := by simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨?_, by omega⟩
  rw [place, UInt64.toNat_toUSize, e]
  exact Nat.mod_eq_of_lt (by unfold USize.size at h31; omega)

theorem toNat_and63 (i : UInt64) : (i &&& 63).toNat = i.toNat % 64 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod i.toNat 6

theorem has_eq {t : Bitmap} {i : UInt64} : t.has i = (t.words[(place i).toNat]!).toNat.testBit (i.toNat % 64) := by
  have h := toNat_and63 i
  rw [has, FlatArray.getElem!_usize, Bool.eq_iff_iff, bne_iff_ne]
  constructor
  · intro hne
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero fun e => hne (UInt64.toNat_inj.mp (e : _ = (0 : UInt64).toNat))
    rw [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true, Bits.testBit_shrU (by omega), h, UInt64.toNat_one, Nat.testBit_one_eq_true_iff_self_eq_zero] at hj
    obtain ⟨hj, rfl⟩ := hj
    simpa using hj
  · intro ht e
    have := congrArg (·.toNat.testBit 0) e
    rw [UInt64.toNat_and, Nat.testBit_and, Bits.testBit_shrU (by omega), h] at this
    simp [ht] at this

theorem has_zeros {n : Nat} {i : UInt64} : (zeros n).has i = false := by
  have h : ∀ k : Nat, (zeros n).words[k]! = 0 := fun k => by
    rw [← FlatArray.getElem!_toArray]
    unfold zeros
    split
    · rw [FlatArray.toArray_replicate, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    · rw [FlatArray.toArray_empty]; rfl
  rw [has_eq, h]; simp

theorem has_add {t : Bitmap} {i j : UInt64} {n : Nat} (ht : t.Room n) (hi : i.toNat < n) (hj : j.toNat < n) : (t.add i).has j = (t.has j || i == j) := by
  obtain ⟨ei, hi'⟩ := toNat_place ht hi
  obtain ⟨ej, hj'⟩ := toNat_place ht hj
  have h1 : ((1 : UInt64) <<< (i &&& 63)).toNat.testBit (j.toNat % 64) = decide (i.toNat % 64 = j.toNat % 64) := by
    rw [Bits.testBit_shlU (by rw [toNat_and63]; omega), toNat_and63, Bool.eq_iff_iff]
    simp only [UInt64.toNat_one, Bool.and_eq_true, decide_eq_true_iff, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  have h2 : (i == j) = (decide (i.toNat / 64 = j.toNat / 64) && decide (i.toNat % 64 = j.toNat % 64)) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_iff, ← UInt64.toNat_inj]; omega
  rw [has_eq, has_eq, add]
  simp only [FlatArray.uset!_eq, FlatArray.getElem!_usize, FlatArray.getElem!_set!, ei, ej, h2]
  by_cases e : i.toNat / 64 = j.toNat / 64
  · rw [ite_eq_left ⟨e, hi'⟩, UInt64.toNat_or, Nat.testBit_or, h1, e]; simp
  · rw [ite_eq_right (by simp [e])]; simp [e]

/-- A number above `i`, with nothing of the set in between: passes over the rest of an empty word at once. -/
@[inline] def after (t : @& Bitmap) (i : UInt64) : UInt64 :=
  if t.words[place i]! == 0 && i < (i ||| 63) + 1 then (i ||| 63) + 1 else i + 1

theorem lt_after {t : Bitmap} {i n : UInt64} (h : i < n) : i < t.after i := by
  unfold after
  split
  · next c => simp only [Bool.and_eq_true, decide_eq_true_iff] at c; exact c.2
  · rw [UInt64.lt_iff_toNat_lt] at *; have := n.toNat_lt; simp only [UInt64.toNat_add, UInt64.toNat_one]; omega

theorem toNat_or63 (i : UInt64) : (i ||| 63).toNat = i.toNat / 64 * 64 + 63 := by
  have h : (i.toNat ||| 63) / 64 = i.toNat / 64 ∧ (i.toNat ||| 63) % 64 = 63 := by
    constructor
    · rw [show 64 = 2 ^ 6 from rfl, Nat.or_div_two_pow]; simp
    · rw [show 64 = 2 ^ 6 from rfl, Nat.or_mod_two_pow]
      exact Nat.eq_of_testBit_eq fun k => by
        rw [Nat.testBit_or, show 63 % 2 ^ 6 = 2 ^ 6 - 1 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]; cases decide (k < 6) <;> simp
  rw [UInt64.toNat_or, show (63 : UInt64).toNat = 63 from rfl]; omega

theorem not_has_of_lt_after {t : Bitmap} {i j : UInt64} {n : Nat} (ht : t.Room n) (hj : j.toNat < n) (h : i < j) (ha : j < t.after i) : t.has j = false := by
  have hi : i.toNat < n := by rw [UInt64.lt_iff_toNat_lt] at h; omega
  unfold after at ha
  split at ha
  · next c =>
    simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at c
    have o := toNat_or63 i
    have e : j.toNat / 64 = i.toNat / 64 := by
      have := c.2
      simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, o, UInt64.toNat_one] at this ha h
      omega
    rw [has_eq, (toNat_place ht hj).1, e, ← (toNat_place ht hi).1, ← FlatArray.getElem!_usize, c.1]; simp
  · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_one] at ha h; omega

end Bitmap
