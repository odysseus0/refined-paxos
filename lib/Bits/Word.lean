module

public import Bits.Class

@[expose] public section

/-! # The bits of a word: laws for reading and writing some of them, and two values side by side -/

namespace Bits

theorem testBit_of_lt {x : UInt64} {k i : Nat} (h : x.toNat < 2 ^ k) (hi : k ≤ i) : x.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

theorem testBit_shlU {x o : UInt64} {i : Nat} (ho : o.toNat < 64) :
    (x <<< o).toNat.testBit i = (decide (i < 64) && decide (o.toNat ≤ i) && x.toNat.testBit (i - o.toNat)) := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt ho, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_assoc]

theorem testBit_shrU {x o : UInt64} {i : Nat} (ho : o.toNat < 64) :
    (x >>> o).toNat.testBit i = x.toNat.testBit (o.toNat + i) := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt ho, Nat.testBit_shiftRight]

theorem toNat_small {k : Nat} (hk : k ≤ 64) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)

theorem testBit_not {x : UInt64} {i : Nat} (hi : i < 64) : (~~~x).toNat.testBit i = !x.toNat.testBit i := by
  rw [UInt64.toNat_not, show UInt64.size - 1 - x.toNat = 2 ^ 64 - (x.toNat + 1) by simp [UInt64.size],
    Nat.testBit_two_pow_sub_succ x.toNat_lt]
  simp [hi]

end Bits
