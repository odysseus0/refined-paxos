module

public import Bits.Fin

@[expose] public section

/-! # Short vectors in one word -/

/-- `n` values of `α` in one word. The interface is that of `Vector α n`. -/
structure PackedVec (α : Type) [Bits α] (n : Nat) where
  word : UInt64
  isLt : word.toNat < 2 ^ (n * Bits.bits α)
  fits : n * Bits.bits α ≤ 64

namespace PackedVec

open Bits

variable {α : Type} [Bits α] {n : Nat}

/-- The first bit of element `i`. -/
@[inline] def off (α : Type) [Bits α] (i : UInt64) : UInt64 := i * UInt64.ofNat (bits α)

/-- Every element takes at least one bit. -/
class Pos (α : Type) [Bits α] : Prop where
  pos : 0 < bits α

instance [h : Bits.Same (Nat.ble 1 (bits α)) true] : Pos α := ⟨Nat.le_of_ble_eq_true h.out⟩

theorem off_toNat [Pos α] {i : UInt64} (hi : i.toNat < n) (h : n * bits α ≤ 64) :
    (off α i).toNat = i.toNat * bits α ∧ i.toNat * bits α + bits α ≤ 64 := by
  have := Nat.mul_le_mul_right (bits α) (show i.toNat + 1 ≤ n from hi)
  rw [Nat.succ_mul] at this
  refine ⟨?_, by omega⟩
  rw [off, UInt64.toNat_mul, toNat_small bits_le, Nat.mod_eq_of_lt (by have := Pos.pos (α := α); omega)]

theorem index_toNat [Pos α] {i : Nat} (hi : i < n) (h : n * bits α ≤ 64) : (UInt64.ofNat i).toNat = i := by
  have := Nat.mul_le_mul_left n (Pos.pos (α := α))
  exact toNat_small (by omega)

/-- Element `i`, for a machine-word index. -/
@[inline] def uget (v : PackedVec α n) (i : UInt64) : α := ofWord (field v.word (off α i) (bits α))

@[inline] def get (v : PackedVec α n) (i : Nat) (_ : i < n) : α := v.uget (UInt64.ofNat i)

@[inline] instance : GetElem (PackedVec α n) Nat α fun _ i => i < n := ⟨get⟩

@[inline] instance : GetElem (PackedVec α n) (UFin n) α fun _ _ => True := ⟨fun v i _ => v.uget i.val⟩

@[grind =] theorem getElem_ufin {v : PackedVec α n} {i : UFin n} : v[i] = v[i.toNat]'i.isLt := by
  show v.uget i.val = v.uget (UInt64.ofNat i.val.toNat)
  simp

@[inline] instance : GetElem? (PackedVec α n) Nat α fun _ i => i < n where
  getElem? v i := if h : i < n then some (v.get i h) else none
  getElem! v i := if h : i < n then v.get i h else default

instance : LawfulGetElem (PackedVec α n) Nat α fun _ i => i < n where
  getElem?_def v i inst := by cases inst <;> rename_i h <;> simp only [h, dite_true, dite_false] <;> (first | exact dite_eq_left h | exact dite_eq_right h)
  getElem!_def v i := by show dite .. = _; split <;> rename_i h <;> simp only [getElem?, h, dite_true, dite_false] <;> rfl

/-- Replace element `i`, for a machine-word index. -/
@[inline] def uset [Pos α] (v : PackedVec α n) (i : UInt64) (x : α) (h : i.toNat < n) : PackedVec α n :=
  ⟨setField v.word (off α i) (bits α) (toWord x), by
    have hp := Pos.pos (α := α)
    obtain ⟨h1, h2⟩ := off_toNat h v.fits
    refine lt_of_testBit fun j hj => ?_
    by_cases hj' : j < 64
    · rw [testBit_setField (by omega) bits_le (toWord_lt x) hj', testBit_of_lt v.isLt hj, ite_eq_right]
      have := Nat.mul_le_mul_right (bits α) (show i.toNat + 1 ≤ n from h)
      rw [Nat.succ_mul] at this; omega
    · exact testBit_of_lt (UInt64.toNat_lt _) (by omega), v.fits⟩

@[inline] def set [Pos α] (v : PackedVec α n) (i : Nat) (x : α) (h : i < n) : PackedVec α n :=
  v.uset (UInt64.ofNat i) x (by rw [index_toNat (α := α) h v.fits]; exact h)

/-- `set` at an index that is in range by its type. -/
@[inline] def setAt [Pos α] (v : PackedVec α n) (i : UFin n) (x : α) : PackedVec α n := v.uset i.val x i.isLt

theorem uget_uset [Pos α] {v : PackedVec α n} {i j : UInt64} {x : α} {h : i.toNat < n} (hj : j.toNat < n) :
    (v.uset i x h).uget j = if i = j then x else v.uget j := by
  have hp := Pos.pos (α := α)
  obtain ⟨h1, h2⟩ := off_toNat h v.fits
  obtain ⟨h3, h4⟩ := off_toNat hj v.fits
  have hb := bits_le (α := α)
  unfold uset uget
  split
  · rename_i e; subst e
    refine Eq.trans (congrArg ofWord (Bits.ext fun k hk => ?_)) (ofWord_toWord x)
    rw [testBit_field (by omega) hb]
    by_cases hk' : k < bits α
    · rw [testBit_setField (by omega) hb (toWord_lt x) (by omega)]; simp [hk']
    · simp [hk', testBit_of_lt (toWord_lt x) (by omega : bits α ≤ k)]
  · rename_i e
    have e : i.toNat ≠ j.toNat := fun h => e (UInt64.toNat_inj.mp h)
    refine congrArg ofWord (Bits.ext fun k hk => ?_)
    rw [testBit_field (by omega) hb, testBit_field (by omega) hb]
    by_cases hk' : k < bits α
    · rw [testBit_setField (by omega) hb (toWord_lt x) (by omega), ite_eq_right]
      rcases Nat.lt_or_gt_of_ne e with h5 | h5
      · have := Nat.mul_le_mul_right (bits α) (show i.toNat + 1 ≤ j.toNat from h5)
        rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right (bits α) (show j.toNat + 1 ≤ i.toNat from h5)
        rw [Nat.succ_mul] at this; omega
    · simp [hk']

theorem getElem_set [Pos α] {v : PackedVec α n} {i j : Nat} {x : α} {h : i < n} (hj : j < n) :
    (v.set i x h)[j] = if i = j then x else v[j] := by
  have hi := index_toNat (α := α) h v.fits
  have hj' := index_toNat (α := α) hj v.fits
  refine (uget_uset (by rw [hj']; exact hj)).trans ?_
  by_cases e : i = j
  · simp [e]
  · rw [ite_eq_right fun h => e (by rw [← hi, ← hj', h]), ite_eq_right e]; rfl

theorem getElem_setAt [Pos α] {v : PackedVec α n} {i j : UFin n} {x : α} :
    (v.setAt i x)[j] = if i = j then x else v[j] := by
  refine (uget_uset j.isLt).trans ?_
  by_cases e : i = j
  · simp [e]
  · rw [ite_eq_right fun h => e (UFin.ext h), ite_eq_right e]; rfl

@[grind =] theorem getElem_setAt_nat [Pos α] {v : PackedVec α n} {i : UFin n} {j : Nat} {x : α} (hj : j < n) :
    (v.setAt i x)[j] = if i.toNat = j then x else v[j] := by
  have hj' := index_toNat (α := α) hj v.fits
  refine (uget_uset (by rw [hj']; exact hj)).trans ?_
  by_cases e : i.toNat = j
  · rw [ite_eq_left (UInt64.toNat_inj.mp (e.trans hj'.symm)), ite_eq_left e]
  · rw [ite_eq_right fun h => e (by rw [← hj', ← h]; rfl), ite_eq_right e]; rfl

/-- `set`, which does nothing when `i` is out of range. -/
@[inline] def set! [Pos α] (v : PackedVec α n) (i : Nat) (x : α) : PackedVec α n := if h : i < n then v.set i x h else v

theorem ext {v w : PackedVec α n} (h : v.word = w.word) : v = w := by cases v; cases w; cases h; rfl

@[inline] instance : DecidableEq (PackedVec α n) := fun v w => decidable_of_iff (v.word = w.word) ⟨ext, congrArg _⟩

@[inline] def decode [fits : Bits.Same (Nat.ble (n * Bits.bits α) 64) true] (w : UInt64) : PackedVec α n :=
  ⟨w &&& low (n * Bits.bits α), by
    have h := Nat.le_of_ble_eq_true fits.out
    refine lt_of_testBit fun i hi => ?_
    rw [UInt64.toNat_and, Nat.testBit_and, testBit_low h]; simp [show ¬ i < n * Bits.bits α by omega], Nat.le_of_ble_eq_true fits.out⟩

/-- The vector fits in a word. -/
@[inline] instance instBits [fits : Bits.Same (Nat.ble (n * Bits.bits α) 64) true] : Bits (PackedVec α n) where
  bits := n * Bits.bits α
  bits_le := Nat.le_of_ble_eq_true fits.out
  toWord := word
  ofWord := decode
  ofWord_toWord v := by
    have h := Nat.le_of_ble_eq_true fits.out
    refine ext (Bits.ext fun i hi => ?_)
    rw [decode, UInt64.toNat_and, Nat.testBit_and, testBit_low h]
    by_cases hi' : i < n * Bits.bits α
    · simp [hi']
    · simp [hi', testBit_of_lt v.isLt (by omega : n * Bits.bits α ≤ i)]
  toWord_lt v := v.isLt

/-- `n` copies of the value whose bits are 0. -/
@[inline] def zeros (h : n * Bits.bits α ≤ 64 := by decide) : PackedVec α n := ⟨0, by simpa using Nat.two_pow_pos _, h⟩

@[inline] instance [fits : Bits.Same (Nat.ble (n * Bits.bits α) 64) true] : Inhabited (PackedVec α n) := ⟨zeros (Nat.le_of_ble_eq_true fits.out)⟩

@[grind =] theorem getElem_zeros {h : n * Bits.bits α ≤ 64} {i : Nat} (hi : i < n) : (zeros h : PackedVec α n)[i] = ofWord 0 := by
  show ofWord (field 0 _ _) = _
  rw [field]; simp

/-- `n` values given by a function. -/
@[inline] def ofFn [Pos α] (f : (i : Nat) → i < n → α) (h : n * Bits.bits α ≤ 64 := by decide) : PackedVec α n :=
  Nat.fold n (fun i hi v => v.set i (f i hi) hi) (zeros h)

/-- The elements, as an array of Lean. -/
def toArray (v : PackedVec α n) : Array α := Array.ofFn fun i : Fin n => v[i.1]

instance [Repr α] : Repr (PackedVec α n) := ⟨fun v p => reprPrec v.toArray p⟩
@[inline] instance : Hashable (PackedVec α n) := ⟨fun v => hash v.word⟩

theorem getElem_ofFn [Pos α] {f : (i : Nat) → i < n → α} {h} {i : Nat} (hi : i < n) : (ofFn f h)[i] = f i hi := by
  have : ∀ k (hk : k ≤ n), ∀ i (hi : i < k), (Nat.fold k (fun i hi v => v.set i (f i (by omega)) (by omega)) (zeros h))[i]'(by omega) = f i (by omega) := by
    intro k hk
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rw [Nat.fold_succ]
      refine (getElem_set (h := show k < n by omega) (by omega)).trans ?_
      split
      · rename_i e; subst e; rfl
      · exact ih (by omega) i (by omega)
  exact this n (Nat.le_refl _) i hi

@[inline] def replicate [Pos α] (n : Nat) (x : α) (h : n * Bits.bits α ≤ 64 := by decide) : PackedVec α n := ofFn (fun _ _ => x) h

@[simp] theorem getElem_replicate [Pos α] {x : α} {h} {i : Nat} (hi : i < n) : (replicate n x h)[i] = x := getElem_ofFn hi

/-! ## A plain vector, packed

`map f v` has `f` of each element of the plain `v`. To compute with it is to compute with `v`: `getElem_map`, `set_map`, `setAt_map`. Two of them are the same only if the plain ones are: `map_inj`.

Two packed vectors with the same elements need not be the same, because a word that is too large reads as the last value. `Holds v f` says that the words are those of the values, and then they are the same. -/

/-- The bits of element `i`. -/
def raw (v : PackedVec α n) (i : Nat) : UInt64 := field v.word (off α (UInt64.ofNat i)) (bits α)

/-- `v` has the values that `f` gives, and their words. -/
def Holds (v : PackedVec α n) (f : (i : Nat) → i < n → α) : Prop := ∀ i (hi : i < n), v.raw i = toWord (f i hi)

theorem testBit_raw [Pos α] {v : PackedVec α n} {i j : Nat} (hi : i < n) : (v.raw i).toNat.testBit j = (v.word.toNat.testBit (i * bits α + j) && decide (j < bits α)) := by
  have hp := Pos.pos (α := α)
  have e := index_toNat (α := α) hi v.fits
  obtain ⟨h1, h2⟩ := off_toNat (α := α) (i := .ofNat i) (by rw [e]; exact hi) v.fits
  rw [e] at h1 h2
  rw [raw, testBit_field (by omega) bits_le, h1]

theorem Holds.eq [Pos α] {v w : PackedVec α n} {f} (hv : Holds v f) (hw : Holds w f) : v = w := by
  have hp := Pos.pos (α := α)
  refine ext (Bits.ext fun j _ => ?_)
  by_cases hj : j < n * bits α
  · have hi : j / bits α < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj)
    have h := congrArg (·.toNat.testBit (j % bits α)) ((hv _ hi).trans (hw _ hi).symm)
    simpa [testBit_raw hi, Nat.div_add_mod', Nat.mod_lt _ hp] using h
  · rw [testBit_of_lt v.isLt (by omega), testBit_of_lt w.isLt (by omega)]

theorem Holds.getElem {v : PackedVec α n} {f} (h : Holds v f) {i : Nat} (hi : i < n) : v[i] = f i hi := (congrArg ofWord (h i hi)).trans (ofWord_toWord _)

theorem raw_uset [Pos α] {v : PackedVec α n} {i : UInt64} {j : Nat} {x : α} {h : i.toNat < n} (hj : j < n) : (v.uset i x h).raw j = if i.toNat = j then toWord x else v.raw j := by
  have hp := Pos.pos (α := α)
  have hb := bits_le (α := α)
  obtain ⟨h1, h2⟩ := off_toNat h v.fits
  have h3 := Nat.mul_le_mul_right (bits α) (show j + 1 ≤ n from hj)
  have h4 := v.fits
  rw [Nat.succ_mul] at h3
  refine Bits.ext fun k _ => ?_
  rw [testBit_raw hj]
  by_cases hk : k < bits α
  · rw [uset, testBit_setField (by omega) hb (toWord_lt x) (by omega), h1]
    by_cases e : i.toNat = j
    · rw [ite_eq_left (by rw [e]; omega), ite_eq_left e, e]; simp [hk]
    · rw [ite_eq_right e, testBit_raw hj, ite_eq_right]
      rcases Nat.lt_or_gt_of_ne e with h5 | h5
      · have := Nat.mul_le_mul_right (bits α) (Nat.succ_le_of_lt h5); rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right (bits α) (Nat.succ_le_of_lt h5); rw [Nat.succ_mul] at this; omega
  · split
    · simp [hk, testBit_of_lt (toWord_lt x) (by omega : bits α ≤ k)]
    · simp [testBit_raw hj, hk]

theorem Holds.uset [Pos α] {v : PackedVec α n} {f g} (hv : Holds v f) {i : UInt64} {x : α} (h : i.toNat < n) (hg : ∀ j (hj : j < n), g j hj = if i.toNat = j then x else f j hj) :
    Holds (v.uset i x h) g := fun j hj => by rw [raw_uset hj, hg]; split <;> simp [hv j hj]

theorem holds_ofFn [Pos α] {f : (i : Nat) → i < n → α} {h} : Holds (ofFn f h) f := by
  have : ∀ k (hk : k ≤ n), ∀ i (hi : i < k), (Nat.fold k (fun i hi v => v.set i (f i (by omega)) (by omega)) (zeros h)).raw i = toWord (f i (by omega)) := by
    intro k hk
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rw [Nat.fold_succ, PackedVec.set, raw_uset (by omega), index_toNat (α := α) (show k < n by omega) h]
      split
      · next e => subst e; rfl
      · exact ih (by omega) i (by omega)
  exact fun i hi => this n (Nat.le_refl _) i hi

variable {β : Type}

/-- `f` of each element, packed. -/
@[inline] def map [Pos α] (f : β → α) (v : Vector β n) (h : n * Bits.bits α ≤ 64 := by decide) : PackedVec α n := ofFn (fun i _ => f v[i]) h

variable [Pos α] {f : β → α} {v w : Vector β n} {h : n * Bits.bits α ≤ 64}

@[simp, grind =] theorem getElem_map {i : Nat} (hi : i < n) : (map f v h)[i] = f v[i] := getElem_ofFn hi

theorem uset_map {i : UInt64} (hi : i.toNat < n) {x : β} : (map f v h).uset i (f x) hi = map f (v.set i.toNat x) h :=
  (holds_ofFn.uset hi fun j hj => by simp only [Vector.getElem_set]; split <;> rfl).eq holds_ofFn

@[simp] theorem set_map {i : Nat} (hi : i < n) {x : β} : (map f v h).set i (f x) hi = map f (v.set i x) h := by
  have e := index_toNat (α := α) hi h
  rw [PackedVec.set, uset_map]; simp only [e]

@[simp] theorem setAt_map {i : UFin n} {x : β} : (map f v h).setAt i (f x) = map f (v.set i.toNat x i.isLt) h := uset_map i.isLt

/-- A packed vector that has all elements of a plain one, and was made by `ofFn`. -/
theorem ofFn_eq_map {g : (i : Nat) → i < n → α} (e : ∀ i (hi : i < n), g i hi = f v[i]) : ofFn g h = map f v h := by rw [map]; congr 1; funext i hi; exact e i hi

theorem map_inj (hf : ∀ x y, f x = f y → x = y) (e : map f v h = map f w h) : v = w :=
  Vector.ext fun i hi => hf _ _ (by simpa using congrArg (fun u : PackedVec α n => u[i]) e)

end PackedVec

instance {n : Nat} [NeZero n] : PackedVec.Pos (UFin n) := ⟨(UFin.width_bounds n).1⟩
