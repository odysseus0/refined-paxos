module

public import Std

@[expose] public section

/-! # A value in some bits of a machine word

`Bits α` says how a value of `α` is written in a fixed number of bits, and read back. -/

/-- `α` fits in `bits` bits of one word. Structures of such fields share a word. -/
class Bits (α : Type) where
  bits : Nat
  bits_le : bits ≤ 64
  toWord : α → UInt64
  ofWord : UInt64 → α
  ofWord_toWord : ∀ x, ofWord (toWord x) = x
  toWord_lt : ∀ x, (toWord x).toNat < 2 ^ bits

namespace Bits

/-! ## One-word types -/

@[inline] instance : Bits UInt64 where
  bits := 64
  bits_le := by decide
  toWord x := x
  ofWord x := x
  ofWord_toWord _ := rfl
  toWord_lt x := x.toNat_lt

end Bits
