module

public import Bits.Word

@[expose] public section

/-! # Bounded numbers -/

/-- `Fin n` as an unboxed machine word. -/
structure UFin (n : Nat) where
  val : UInt64
  isLt : val.toNat < n
  deriving DecidableEq

namespace UFin

variable {n : Nat}

theorem ext {x y : UFin n} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl

@[inline] def toNat (x : UFin n) : Nat := x.val.toNat
@[inline] def toFin (x : UFin n) : Fin n := ⟨x.val.toNat, x.isLt⟩

/-- `x` modulo `n`, as `Fin.ofNat`. -/
@[inline] def ofNat (n : Nat) [NeZero n] (x : Nat) : UFin n :=
  if hn : n ≤ 2 ^ 32 then
    if h : x < n then ⟨UInt64.ofNat x, by rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]; exact h⟩
    else ⟨UInt64.ofNat (x % n), by
      have := Nat.mod_lt x (Nat.pos_of_ne_zero (NeZero.ne n))
      rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]; exact this⟩
  else ⟨UInt64.ofNat (x % n), by
    rw [UInt64.toNat_ofNat']
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n)))⟩

@[inline] instance [NeZero n] {k : Nat} : OfNat (UFin n) k := ⟨ofNat n k⟩
instance [NeZero n] : Inhabited (UFin n) := ⟨0⟩

@[inline] instance : LT (UFin n) := ⟨fun x y => x.val < y.val⟩
@[inline] instance : LE (UFin n) := ⟨fun x y => x.val ≤ y.val⟩
@[inline] instance (x y : UFin n) : Decidable (x < y) := inferInstanceAs (Decidable (x.val < y.val))
@[inline] instance (x y : UFin n) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x.val ≤ y.val))
instance : ToString (UFin n) := ⟨fun x => toString x.val⟩
instance : Repr (UFin n) := ⟨fun x => reprPrec x.val⟩
@[inline] instance : Hashable (UFin n) := ⟨fun x => hash x.val⟩

theorem toNat_lt {x : UFin n} : x.toNat < n := x.isLt

theorem toNat_inj {x y : UFin n} : x.toNat = y.toNat ↔ x = y := ⟨fun h => ext (UInt64.toNat_inj.mp h), congrArg _⟩

@[simp, grind =] theorem le_iff {x y : UFin n} : x ≤ y ↔ x.toNat ≤ y.toNat := UInt64.le_iff_toNat_le
@[simp, grind =] theorem lt_iff {x y : UFin n} : x < y ↔ x.toNat < y.toNat := UInt64.lt_iff_toNat_lt

theorem toNat_ofNat [NeZero n] {k : Nat} (hn : n ≤ 2 ^ 32) : (ofNat n k).toNat = k % n := by
  unfold ofNat toNat
  have := Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [dite_eq_left hn]
  split
  · rename_i h; rw [Nat.mod_eq_of_lt h]; exact UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  · exact UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)

/-- `x % n`, for a word. -/
@[inline] def ofUInt64 (n : Nat) [NeZero n] (x : UInt64) : UFin n :=
  if hn : n ≤ 2 ^ 32 then
    ⟨if x < UInt64.ofNat n then x else x % UInt64.ofNat n, by
      have hp := Nat.pos_of_ne_zero (NeZero.ne n)
      have e : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
      split
      · rename_i h; simpa [e] using UInt64.lt_iff_toNat_lt.mp h
      · rw [UInt64.toNat_mod, e]; exact Nat.mod_lt _ hp⟩
  else ofNat n x.toNat

theorem val_ofUInt64 [NeZero n] {x : UInt64} (hn : n ≤ 2 ^ 32) : (ofUInt64 n x).toNat = x.toNat % n := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne n)
  have e : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  unfold ofUInt64 toNat
  rw [dite_eq_left hn]
  dsimp only
  split
  · rename_i h; have := UInt64.lt_iff_toNat_lt.mp h; rw [e] at this; rw [Nat.mod_eq_of_lt this]
  · rw [UInt64.toNat_mod, e]

/-- Addition modulo `n`, as for `Fin n`. -/
@[inline] instance [NeZero n] : Add (UFin n) := ⟨fun x y => if n ≤ 2 ^ 32 then ofUInt64 n (x.val + y.val) else ofNat n (x.toNat + y.toNat)⟩

/-- Subtraction modulo `n`, as for `Fin n`. -/
@[inline] instance : Sub (UFin n) := ⟨fun x y =>
  if h : y.val ≤ x.val then ⟨x.val - y.val, by
    have := x.isLt; rw [UInt64.toNat_sub_of_le _ _ h]; omega⟩
  else ⟨UInt64.ofNat (n - (y.val - x.val).toNat), by
    have h : x.val.toNat < y.val.toNat := Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr h)
    have := y.isLt
    have := y.val.toNat_lt
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), UInt64.toNat_ofNat']
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)⟩⟩

theorem toNat_sub {x y : UFin n} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := by
  have h' : y.val ≤ x.val := UInt64.le_iff_toNat_le.mpr h
  show (dite _ _ _ : UFin n).toNat = _
  rw [dite_eq_left h']; exact UInt64.toNat_sub_of_le _ _ h'

theorem toNat_add [NeZero n] {x y : UFin n} (hn : n ≤ 2 ^ 32) : (x + y).toNat = (x.toNat + y.toNat) % n := by
  show (if _ then _ else _ : UFin n).toNat = _
  rw [ite_eq_left hn, val_ofUInt64 hn, UInt64.toNat_add]
  have := x.isLt; have := y.isLt
  rw [Nat.mod_eq_of_lt (a := x.val.toNat + y.val.toNat) (by omega)]; rfl

/-- `if`, for conditions that Lean evaluates while it looks for an instance. -/
@[reducible, macro_inline] def pick (c : Bool) (x y : Nat) : Nat := match c with | true => x | false => y

/-- Bits for the numbers below `n`. Written as tests that the compiler decides when `n` is a literal. -/
@[reducible, inline] def width (n : Nat) : Nat :=
  pick (Nat.ble n (2 ^ 8))
    (pick (Nat.ble n 2) 1 (pick (Nat.ble n 4) 2 (pick (Nat.ble n 8) 3 (pick (Nat.ble n 16) 4 (pick (Nat.ble n 32) 5
      (pick (Nat.ble n 64) 6 (pick (Nat.ble n 128) 7 8)))))))
    (pick (Nat.ble n (2 ^ 10)) 10 (pick (Nat.ble n (2 ^ 12)) 12 (pick (Nat.ble n (2 ^ 16)) 16 (pick (Nat.ble n (2 ^ 20)) 20
      (pick (Nat.ble n (2 ^ 24)) 24 (pick (Nat.ble n (2 ^ 32)) 32 (pick (Nat.ble n (2 ^ 48)) 48 64)))))))

theorem width_eq (n : Nat) : width n =
    if n ≤ 2 ^ 8 then
      if n ≤ 2 then 1 else if n ≤ 4 then 2 else if n ≤ 8 then 3 else if n ≤ 16 then 4 else if n ≤ 32 then 5
      else if n ≤ 64 then 6 else if n ≤ 128 then 7 else 8
    else if n ≤ 2 ^ 10 then 10 else if n ≤ 2 ^ 12 then 12 else if n ≤ 2 ^ 16 then 16 else if n ≤ 2 ^ 20 then 20
    else if n ≤ 2 ^ 24 then 24 else if n ≤ 2 ^ 32 then 32 else if n ≤ 2 ^ 48 then 48 else 64 := by
  have h : ∀ (a b x y : Nat), pick (Nat.ble a b) x y = if a ≤ b then x else y := by
    intro a b x y
    by_cases h : a ≤ b
    · rw [ite_eq_left h, Nat.ble_eq_true_of_le h]
    · rw [ite_eq_right h, Bool.eq_false_iff.mpr (mt Nat.le_of_ble_eq_true h)]
  simp only [width, h]

theorem width_bounds (n : Nat) : 0 < width n ∧ width n ≤ 64 := by rw [width_eq]; grind

theorem le_width {n : Nat} (h : n ≤ 2 ^ 64) : n ≤ 2 ^ width n := by
  rw [width_eq]
  repeat' split
  all_goals omega

/-- The number that a word stands for, if it is one below `n`. -/
@[inline] def check (n : Nat) (w : UInt64) : Option (UFin n) :=
  if hn : n ≤ 2 ^ 32 then
    if h : w < UInt64.ofNat n then some ⟨w, by
      have := UInt64.lt_iff_toNat_lt.mp h
      rwa [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)] at this⟩ else none
  else if h : w.toNat < n then some ⟨w, h⟩ else none

theorem check_val (x : UFin n) : check n x.val = some x := by
  unfold check
  split
  · rw [dite_eq_left]
    have := x.isLt
    exact UInt64.lt_iff_toNat_lt.mpr (by rwa [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)])
  · rw [dite_eq_left x.isLt]

@[inline] def decode [NeZero n] (w : UInt64) : UFin n :=
  match check n w with
  | some x => x
  | none => ⟨UInt64.ofNat (n - 1), by
    have := Nat.pos_of_ne_zero (NeZero.ne n)
    exact Nat.lt_of_le_of_lt (UInt64.toNat_ofNat' ▸ Nat.mod_le _ _) (by omega)⟩

@[inline] instance [NeZero n] : Bits (UFin n) where
  bits := width n
  bits_le := (width_bounds n).2
  toWord x := x.val
  ofWord := decode
  ofWord_toWord x := by simp [decode, check_val]
  toWord_lt x := by
    by_cases h : n ≤ 2 ^ 64
    · exact Nat.lt_of_lt_of_le x.isLt (le_width h)
    · rw [show width n = 64 by rw [width_eq]; grind]; exact x.val.toNat_lt

theorem toNat_decode [NeZero n] (h : n ≤ 2 ^ 64) (w : UInt64) : (decode w : UFin n).val.toNat = min w.toNat (n - 1) := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne n)
  unfold decode
  by_cases c : w.toNat < n
  · rw [check_val ⟨w, c⟩]; dsimp only; omega
  · have : check n w = none := by
      unfold check
      split
      · rw [dite_eq_right]
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]; exact c
      · rfl
    rw [this]; dsimp only
    rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]; omega

end UFin

/-! ## Bounded types of Lean

These fields can stay as they are in a record that is stored. Reading one gives a `Nat` below 2^63 back, which is not a heap object. -/

namespace Bits

/-- Solved by computing both sides. It lets an instance have a condition on a number that is written out. -/
class Same (a b : Bool) : Prop where
  out : a = b

instance {a : Bool} : Same a a := ⟨rfl⟩

/-- `Fin n` fits in a word. Lean finds this for a number and for an `abbrev`. For a variable `n` it has to be an assumption. -/
class Small (n : Nat) : Prop where
  le : n ≤ 2 ^ 64

instance {n : Nat} [h : Same (Nat.ble n (2 ^ 64)) true] : Small n := ⟨Nat.le_of_ble_eq_true h.out⟩

@[inline] def toUFin {n : Nat} [Small n] (x : Fin n) : UFin n :=
  ⟨UInt64.ofNat x.val, by rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le x.isLt Small.le)]; exact x.isLt⟩

theorem toFin_toUFin {n : Nat} [Small n] (x : Fin n) : (toUFin x).toFin = x :=
  Fin.ext (UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le x.isLt Small.le))

@[inline] instance {n : Nat} [NeZero n] [Small n] : Bits (Fin n) := Bits.ofIso toUFin UFin.toFin toFin_toUFin

@[inline] instance {n : Nat} [NeZero n] [Small n] : Ranked (UFin n) where
  card := n
  card_pos := Nat.pos_of_ne_zero (NeZero.ne n)
  card_le_pow := UFin.le_width Small.le
  toNat_ofWord w _ := UFin.toNat_decode Small.le w

@[inline] instance {n : Nat} [NeZero n] [Small n] : Ranked (Fin n) where
  card := n
  card_pos := Nat.pos_of_ne_zero (NeZero.ne n)
  card_le_pow := UFin.le_width Small.le
  toNat_ofWord w _ := by
    show (toUFin (UFin.decode w : UFin n).toFin).val.toNat = _
    have e : toUFin (UFin.decode w : UFin n).toFin = UFin.decode w := UFin.ext (by simp [toUFin, UFin.toFin])
    rw [e]; exact UFin.toNat_decode Small.le w

instance {n : Nat} [NeZero n] : Ordered (UFin n) := ⟨fun _ _ => Iff.rfl⟩

instance {n : Nat} [NeZero n] [Small n] : Ordered (Fin n) := ⟨fun x y => by
  have h : ∀ x : Fin n, (toUFin x).val.toNat = x.val := fun x => UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le x.isLt Small.le)
  show _ ↔ (toUFin x).val ≤ (toUFin y).val
  rw [UInt64.le_iff_toNat_le, h, h]; exact Fin.le_def⟩

@[inline] instance {w : Nat} [Small (2 ^ w)] : Bits (BitVec w) := Bits.ofIso BitVec.toFin BitVec.ofFin fun _ => rfl

/-- `none` and `some x` as a `Bool` and a value. -/
@[inline] def ofOption {α : Type} (zero : α) (x : Option α) : Bool × α := match x with | some x => (true, x) | none => (false, zero)

@[inline] def toOption {α : Type} (p : Bool × α) : Option α := if p.1 then some p.2 else none

theorem toOption_ofOption {α : Type} (zero : α) (x : Option α) : toOption (ofOption zero x) = x := by cases x <;> rfl

/-- One bit more than `α`, if that fits in a word. -/
@[inline] instance option {α : Type} [Bits α] [h : Same (Nat.ble (Bits.bits Bool + Bits.bits α) 64) true] : Bits (Option α) :=
  @Bits.ofIso _ _ (Bits.pair (Nat.le_of_ble_eq_true h.out)) (ofOption (Bits.ofWord 0)) toOption (toOption_ofOption _)

end Bits

