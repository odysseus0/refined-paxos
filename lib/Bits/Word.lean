module

public import Bits.Class

@[expose] public section

/-! # The bits of a word: laws for reading and writing some of them, and two values side by side -/

namespace Bits

theorem testBit_of_lt {x : UInt64} {k i : Nat} (h : x.toNat < 2 ^ k) (hi : k ≤ i) : x.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

/-- `k` ones. -/
@[inline] def low (k : Nat) : UInt64 := if k < 64 then (1 <<< UInt64.ofNat k) - 1 else 0xFFFFFFFFFFFFFFFF

theorem toNat_low {k : Nat} (h : k ≤ 64) : (low k).toNat = 2 ^ k - 1 := by
  unfold low
  split
  · rename_i h; exact toNat_lowMask h
  · obtain rfl : k = 64 := by omega
    rfl

theorem testBit_low {k i : Nat} (h : k ≤ 64) : (low k).toNat.testBit i = decide (i < k) := by
  rw [toNat_low h, Nat.testBit_two_pow_sub_one]

theorem ext {x y : UInt64} (h : ∀ i < 64, x.toNat.testBit i = y.toNat.testBit i) : x = y := by
  refine UInt64.toNat_inj.mp (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < 64
  · exact h i hi
  · rw [testBit_of_lt x.toNat_lt (by omega), testBit_of_lt y.toNat_lt (by omega)]

theorem testBit_shlU {x o : UInt64} {i : Nat} (ho : o.toNat < 64) :
    (x <<< o).toNat.testBit i = (decide (i < 64) && decide (o.toNat ≤ i) && x.toNat.testBit (i - o.toNat)) := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt ho, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_assoc]

theorem testBit_shrU {x o : UInt64} {i : Nat} (ho : o.toNat < 64) :
    (x >>> o).toNat.testBit i = x.toNat.testBit (o.toNat + i) := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt ho, Nat.testBit_shiftRight]

theorem toNat_small {k : Nat} (hk : k ≤ 64) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)

theorem testBit_shl {x : UInt64} {k i : Nat} (hk : k < 64) :
    (x <<< UInt64.ofNat k).toNat.testBit i = (decide (i < 64) && decide (k ≤ i) && x.toNat.testBit (i - k)) := by
  rw [testBit_shlU (by rw [toNat_small (by omega)]; exact hk), toNat_small (by omega)]

theorem testBit_shr {x : UInt64} {k i : Nat} (hk : k < 64) :
    (x >>> UInt64.ofNat k).toNat.testBit i = x.toNat.testBit (k + i) := by
  rw [testBit_shrU (by rw [toNat_small (by omega)]; exact hk), toNat_small (by omega)]

theorem lt_of_testBit {x : UInt64} {k : Nat} (h : ∀ i, k ≤ i → x.toNat.testBit i = false) : x.toNat < 2 ^ k :=
  Nat.lt_pow_two_of_testBit _ h

/-- Read the `k` bits from bit `o` on. -/
@[inline] def field (x o : UInt64) (k : Nat) : UInt64 := (x >>> o) &&& low k

theorem testBit_field {x o : UInt64} {k i : Nat} (ho : o.toNat < 64) (hk : k ≤ 64) :
    (field x o k).toNat.testBit i = (x.toNat.testBit (o.toNat + i) && decide (i < k)) := by
  rw [field, UInt64.toNat_and, Nat.testBit_and, testBit_shrU ho, testBit_low hk]

/-- Write `v` into the `k` bits from bit `o` on. -/
@[inline] def setField (x o : UInt64) (k : Nat) (v : UInt64) : UInt64 :=
  (x &&& ~~~(low k <<< o)) ||| (v <<< o)

theorem testBit_not {x : UInt64} {i : Nat} (hi : i < 64) : (~~~x).toNat.testBit i = !x.toNat.testBit i := by
  rw [UInt64.toNat_not, show UInt64.size - 1 - x.toNat = 2 ^ 64 - (x.toNat + 1) by simp [UInt64.size],
    Nat.testBit_two_pow_sub_succ x.toNat_lt]
  simp [hi]

theorem testBit_setField {x v o : UInt64} {k i : Nat} (ho : o.toNat < 64) (hk : k ≤ 64) (hv : v.toNat < 2 ^ k) (hi : i < 64) :
    (setField x o k v).toNat.testBit i =
      if o.toNat ≤ i ∧ i < o.toNat + k then v.toNat.testBit (i - o.toNat) else x.toNat.testBit i := by
  rw [setField, UInt64.toNat_or, UInt64.toNat_and, Nat.testBit_or, Nat.testBit_and, testBit_not hi, testBit_shlU ho, testBit_shlU ho,
    testBit_low hk]
  split
  · simp [hi, show o.toNat ≤ i by omega, show i - o.toNat < k by omega]
  · by_cases h : o.toNat ≤ i
    · simp [hi, h, show ¬ i - o.toNat < k by omega, testBit_of_lt hv (show k ≤ i - o.toNat by omega)]
    · simp [h]

/-- Two small values side by side. -/
@[inline, instance_reducible] def pair [Bits α] [Bits β] (h : bits α + bits β ≤ 64) : Bits (α × β) where
  bits := bits α + bits β
  bits_le := h
  toWord x := if bits α < 64 then toWord x.1 ||| (toWord x.2 <<< UInt64.ofNat (bits α)) else toWord x.1
  ofWord w := (ofWord (w &&& low (bits α)), ofWord (if bits α < 64 then w >>> UInt64.ofNat (bits α) else 0))
  ofWord_toWord x := by
    have h1 := toWord_lt x.1
    have h2 := toWord_lt x.2
    by_cases ha : bits α < 64
    · simp only [ha, ite_true]
      ext1
      · refine Eq.trans (congrArg ofWord (ext fun i hi => ?_)) (ofWord_toWord x.1)
        rw [UInt64.toNat_and, Nat.testBit_and, testBit_low (by omega), UInt64.toNat_or, Nat.testBit_or, testBit_shl ha]
        by_cases hi' : i < bits α
        · simp [hi', show ¬ bits α ≤ i by omega]
        · simp [hi', testBit_of_lt h1 (by omega : bits α ≤ i)]
      · refine Eq.trans (congrArg ofWord (ext fun i hi => ?_)) (ofWord_toWord x.2)
        rw [testBit_shr ha, UInt64.toNat_or, Nat.testBit_or, testBit_shl ha, testBit_of_lt h1 (by omega)]
        by_cases hi' : bits α + i < 64
        · simp [hi']
        · simp [hi', testBit_of_lt h2 (by omega : bits β ≤ i)]
    · simp only [ha, ite_false]
      ext1
      · refine Eq.trans (congrArg ofWord (ext fun i hi => ?_)) (ofWord_toWord x.1)
        rw [UInt64.toNat_and, Nat.testBit_and, testBit_low (by omega)]; simp [show i < bits α by omega]
      · refine Eq.trans (congrArg ofWord (ext fun i hi => ?_)) (ofWord_toWord x.2)
        rw [testBit_of_lt h2 (by omega : bits β ≤ i)]; simp
  toWord_lt x := by
    have h1 := toWord_lt x.1
    have h2 := toWord_lt x.2
    refine lt_of_testBit fun i hi => ?_
    split
    · rename_i ha
      rw [UInt64.toNat_or, Nat.testBit_or, testBit_shl ha, testBit_of_lt h1 (by omega), testBit_of_lt h2 (by omega : bits β ≤ i - bits α)]
      simp
    · exact testBit_of_lt h1 (by omega)

/-- The layout of a type that is `β` under another name. -/
@[inline, instance_reducible] def ofIso [Bits β] (to : α → β) (of : β → α) (h : ∀ x, of (to x) = x) : Bits α where
  bits := bits β
  bits_le := bits_le
  toWord x := toWord (to x)
  ofWord w := of (ofWord w)
  ofWord_toWord x := by rw [ofWord_toWord, h]
  toWord_lt x := toWord_lt _

end Bits
