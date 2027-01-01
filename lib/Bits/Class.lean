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

/-- The words of the values are the numbers below `card`, and a larger word reads as the last value. So a comparison of words is one of values, also when a word
comes from somewhere else. `Fin n`, `UFin n`, `Bool`, the unsigned integers and enumerations have this. -/
class Bits.Ranked (α : Type) [Bits α] where
  card : Nat
  card_pos : 0 < card
  card_le_pow : card ≤ 2 ^ Bits.bits α
  toNat_ofWord : ∀ w : UInt64, w.toNat < 2 ^ Bits.bits α → (Bits.toWord (Bits.ofWord w : α)).toNat = min w.toNat (card - 1)

/-- The order of the values is that of their words. -/
class Bits.Ordered (α : Type) [Bits α] [LE α] : Prop where
  le_iff : ∀ x y : α, x ≤ y ↔ Bits.toWord x ≤ Bits.toWord y

namespace Bits

/-! ## One-word types -/

@[inline] instance : Bits UInt64 where
  bits := 64
  bits_le := by decide
  toWord x := x
  ofWord x := x
  ofWord_toWord _ := rfl
  toWord_lt x := x.toNat_lt

@[inline] instance : Bits UInt32 where
  bits := 32
  bits_le := by decide
  toWord x := x.toUInt64
  ofWord x := x.toUInt32
  ofWord_toWord x := by simp
  toWord_lt x := by simpa using x.toNat_lt

/-- 64 bits also where a `USize` has 32. -/
@[inline] instance : Bits USize where
  bits := 64
  bits_le := by decide
  toWord x := x.toUInt64
  ofWord x := x.toUSize
  ofWord_toWord x := by simp
  toWord_lt x := x.toUInt64.toNat_lt

@[inline] instance : Bits UInt16 where
  bits := 16
  bits_le := by decide
  toWord x := x.toUInt64
  ofWord x := x.toUInt16
  ofWord_toWord x := by simp
  toWord_lt x := by simpa using x.toNat_lt

@[inline] instance : Bits UInt8 where
  bits := 8
  bits_le := by decide
  toWord x := x.toUInt64
  ofWord x := x.toUInt8
  ofWord_toWord x := by simp
  toWord_lt x := by simpa using x.toNat_lt

@[inline] instance : Bits Int64 where
  bits := 64
  bits_le := by decide
  toWord x := x.toUInt64
  ofWord x := ⟨x⟩
  ofWord_toWord x := by rfl
  toWord_lt x := x.toUInt64.toNat_lt

@[inline] instance : Bits Int32 where
  bits := 32
  bits_le := by decide
  toWord x := x.toUInt32.toUInt64
  ofWord x := ⟨x.toUInt32⟩
  ofWord_toWord x := by simp
  toWord_lt x := by simpa using x.toUInt32.toNat_lt

@[inline] instance : Bits Int16 where
  bits := 16
  bits_le := by decide
  toWord x := x.toUInt16.toUInt64
  ofWord x := ⟨x.toUInt16⟩
  ofWord_toWord x := by simp
  toWord_lt x := by simpa using x.toUInt16.toNat_lt

@[inline] instance : Bits Int8 where
  bits := 8
  bits_le := by decide
  toWord x := x.toUInt8.toUInt64
  ofWord x := ⟨x.toUInt8⟩
  ofWord_toWord x := by simp
  toWord_lt x := by simpa using x.toUInt8.toNat_lt

@[inline] instance : Bits Bool where
  bits := 1
  bits_le := by decide
  toWord x := x.toUInt64
  ofWord x := x != 0
  ofWord_toWord x := by cases x <;> rfl
  toWord_lt x := by cases x <;> decide

theorem toNat_lowMask {k : Nat} (h : k < 64) : ((1 <<< UInt64.ofNat k) - 1 : UInt64).toNat = 2 ^ k - 1 := by
  have h1 : ((1 : UInt64) <<< UInt64.ofNat k).toNat = 2 ^ k := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega), Nat.mod_eq_of_lt h,
      Nat.shiftLeft_eq]
    simpa using Nat.mod_eq_of_lt (show 2 ^ k < 2 ^ 64 from Nat.pow_lt_pow_right (by decide) h)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; exact Nat.one_le_two_pow)), h1]
  rfl

/-! ## Ranks -/

namespace Ranked

/-- For enumerations. -/
theorem of_fin {α : Type} [Bits α] {b n : Nat} (h : ∀ k : Fin (2 ^ b), (toWord (ofWord (UInt64.ofNat k.val) : α)).toNat = min k.val (n - 1)) (w : UInt64)
    (hw : w.toNat < 2 ^ b) : (toWord (ofWord w : α)).toNat = min w.toNat (n - 1) := by
  have := h ⟨w.toNat, hw⟩
  rwa [UInt64.ofNat_toNat] at this

variable {α : Type} [Bits α] [Ranked α]

theorem toWord_lt_card (x : α) : (toWord x).toNat < card α := by
  have h := toNat_ofWord (α := α) (toWord x) (toWord_lt x)
  have := card_pos (α := α)
  rw [ofWord_toWord] at h; omega

theorem toWord_ofWord (w : UInt64) (h : w.toNat < card α) : toWord (ofWord w : α) = w := by
  refine UInt64.toNat_inj.mp ?_
  rw [toNat_ofWord w (Nat.lt_of_lt_of_le h card_le_pow)]; omega

end Ranked

theorem toWord_inj [Bits α] {x y : α} : toWord x = toWord y ↔ x = y :=
  ⟨fun h => by rw [← ofWord_toWord x, ← ofWord_toWord y, h], congrArg _⟩

@[inline] instance : Ranked Bool where
  card := 2
  card_pos := by decide
  card_le_pow := by decide
  toNat_ofWord w h := by
    have : w = 0 ∨ w = 1 := by simp only [← UInt64.toNat_inj]; have h : w.toNat < 2 := h; simp; omega
    rcases this with rfl | rfl <;> rfl

@[inline] instance : Ranked UInt8 where
  card := 256
  card_pos := by decide
  card_le_pow := by decide
  toNat_ofWord w h := by have h : w.toNat < 256 := h; simp [toWord, ofWord]; omega

@[inline] instance : Ranked UInt16 where
  card := 65536
  card_pos := by decide
  card_le_pow := by decide
  toNat_ofWord w h := by have h : w.toNat < 65536 := h; simp [toWord, ofWord]; omega

@[inline] instance : Ranked UInt32 where
  card := 4294967296
  card_pos := by decide
  card_le_pow := by decide
  toNat_ofWord w h := by have h : w.toNat < 4294967296 := h; simp [toWord, ofWord]; omega

instance : Ordered UInt8 := ⟨fun x y => by simp [toWord, UInt8.le_iff_toNat_le, UInt64.le_iff_toNat_le]⟩
instance : Ordered UInt16 := ⟨fun x y => by simp [toWord, UInt16.le_iff_toNat_le, UInt64.le_iff_toNat_le]⟩
instance : Ordered UInt32 := ⟨fun x y => by simp [toWord, UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le]⟩

end Bits
