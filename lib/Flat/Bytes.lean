module

import all Init.Data.ByteArray.Extra
public import Std
public import Flat.Native

@[expose] public section

/-! # 64-bit words in a `ByteArray`

A packed state is one 64-bit word stored as eight bytes, low byte first. `rd` and `wr` are that
layout written out byte by byte; the compiled code uses the unchecked `ugetUInt64LE` and
`usetUInt64LE`, which are proved equal to them. The rest of the proofs needs three facts: a word
read back is the word written (`rd_wr_same`), a write changes only its own eight bytes
(`get!_wr_out`), and a read depends only on its own eight bytes (`rd_congr`). -/

namespace Flat.Bytes

open ByteArray

/-- The word at byte offset `o`. -/
@[inline] def rd (t : ByteArray) (o : Nat) : UInt64 :=
  (t.get! o).toUInt64 ||| ((t.get! (o + 1)).toUInt64 <<< 8) ||| ((t.get! (o + 2)).toUInt64 <<< 16) |||
  ((t.get! (o + 3)).toUInt64 <<< 24) ||| ((t.get! (o + 4)).toUInt64 <<< 32) |||
  ((t.get! (o + 5)).toUInt64 <<< 40) ||| ((t.get! (o + 6)).toUInt64 <<< 48) ||| ((t.get! (o + 7)).toUInt64 <<< 56)

/-- Write the word `w` at byte offset `o`. -/
@[inline] def wr (t : ByteArray) (o : Nat) (w : UInt64) : ByteArray :=
  (((((((t.set! o w.toUInt8).set! (o + 1) (w >>> 8).toUInt8).set! (o + 2) (w >>> 16).toUInt8).set! (o + 3)
    (w >>> 24).toUInt8).set! (o + 4) (w >>> 32).toUInt8).set! (o + 5) (w >>> 40).toUInt8).set! (o + 6)
    (w >>> 48).toUInt8).set! (o + 7) (w >>> 56).toUInt8

/-- A word is the union of its eight bytes, each shifted back to its place. -/
theorem word_rt (w : UInt64) :
    w.toUInt8.toUInt64 ||| ((w >>> 8).toUInt8.toUInt64 <<< 8) ||| ((w >>> 16).toUInt8.toUInt64 <<< 16) |||
    ((w >>> 24).toUInt8.toUInt64 <<< 24) ||| ((w >>> 32).toUInt8.toUInt64 <<< 32) |||
    ((w >>> 40).toUInt8.toUInt64 <<< 40) ||| ((w >>> 48).toUInt8.toUInt64 <<< 48) |||
    ((w >>> 56).toUInt8.toUInt64 <<< 56) = w := by
  refine UInt64.toNat_inj.mp (Nat.eq_of_testBit_eq fun b => ?_)
  have : 64 ≤ b → w.toNat.testBit b = false := fun h =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) h))
  simp only [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  simp only [UInt64.reduceToNat, Nat.reduceMod]
  rcases Nat.lt_or_ge b 64 with hb | hb
  · obtain ⟨k, r, hk, hr, rfl⟩ : ∃ k r, k < 8 ∧ r < 8 ∧ b = 8 * k + r := ⟨b / 8, b % 8, by omega, by omega, by omega⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp (disch := omega) only [Nat.mul_zero, Nat.zero_add, Nat.reduceMul, decide_eq_true, decide_eq_false, hr, hb,
        Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or, ge_iff_le]
      simp
  · simp [this hb, Nat.not_lt.mpr hb]

theorem get!_eq (t : ByteArray) (i : Nat) : t.get! i = t[i]! := by
  show t.data[i]! = t[i]!
  by_cases h : i < t.size
  · rw [getElem!_pos t i h, getElem!_pos t.data i h]; rfl
  · rw [getElem!_neg t i h, getElem!_neg t.data i h]

theorem ba_uget_eq (a : ByteArray) (i : USize) (h : i.toNat < a.size) : a.uget i h = a.get! i.toNat :=
  (getElem!_pos a.data i.toNat h).symm

theorem ba_uset_eq (a : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < a.size) :
    a.uset i v h = a.set! i.toNat v := by
  cases a with | mk data =>
  simp [ByteArray.uset, ByteArray.set!, Array.uset, Array.set!_eq_setIfInBounds, Array.setIfInBounds,
    show i.toNat < data.size from h]

theorem size_uset_ba (a : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < a.size) :
    (a.uset i v h).size = a.size := by
  cases a; simp [ByteArray.uset, ByteArray.size]

theorem get!_set! (t : ByteArray) (i j : Nat) (v : UInt8) (h : i < t.size) :
    (t.set! i v).get! j = if i = j then v else t.get! j := by
  rw [get!_eq, getElem!_set! _ _ _ _ h, get!_eq]

theorem get!_append (a b : ByteArray) (i : Nat) :
    (a ++ b).get! i = if i < a.size then a.get! i else b.get! (i - a.size) := by
  simp only [get!_eq]
  by_cases h : i < (a ++ b).size
  · rw [getElem!_pos (a ++ b) i h]
    rw [size_append] at h
    split
    · rw [getElem_append_left ‹_›, getElem!_pos]
    · rw [getElem_append_right (by omega), getElem!_pos]
  · rw [getElem!_neg (a ++ b) i h]
    rw [size_append] at h
    rw [ite_eq_right (by omega), getElem!_neg b _ (by omega)]

theorem ugetUInt64LE_eq_rd (t : ByteArray) (o : USize) (h : o.toNat + 8 ≤ t.size) :
    t.ugetUInt64LE o h = rd t o.toNat := by
  simp only [ByteArray.ugetUInt64LE, rd, get!_eq]
  grind

theorem usetUInt64LE_eq_wr (t : ByteArray) (o : USize) (w : UInt64) (h : o.toNat + 8 ≤ t.size) :
    t.usetUInt64LE o w h = wr t o.toNat w := by rfl

theorem size_wr (t : ByteArray) (o : Nat) (w : UInt64) : (wr t o w).size = t.size := by
  simp [wr]

theorem get!_wr_out (t : ByteArray) (o : Nat) (w : UInt64) (h : o + 8 ≤ t.size) (j : Nat)
    (hj : j < o ∨ o + 8 ≤ j) : (wr t o w).get! j = t.get! j := by
  simp (disch := first | omega | (simp only [size_set!]; omega)) only [wr, get!_set!]
  grind

theorem rd_wr_same (t : ByteArray) (o : Nat) (w : UInt64) (h : o + 8 ≤ t.size) : rd (wr t o w) o = w := by
  refine Eq.trans ?_ (word_rt w)
  simp (disch := first | omega | (simp only [size_set!]; omega)) only [rd, wr, get!_set!]
  simp

theorem rd_congr (t t' : ByteArray) (o : Nat) (h : ∀ j, o ≤ j → j < o + 8 → t.get! j = t'.get! j) :
    rd t o = rd t' o := by
  grind [rd]

end Flat.Bytes
