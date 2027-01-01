module

public import Bits.Range

@[expose] public section

/-! # Short arrays inside a record

`PackedArray α n` is an array of at most `n` small values. It is one word, so it can be a field of a record that is stored flat. -/

/-- At most `n` values of `α` and how many there are, in one word. The interface is that of `Array α`. -/
structure PackedArray (α : Type) [Bits α] (n : Nat) where
  /-- The elements from bit 0 on, then zeros, and the size from bit `n * bits α` on. -/
  word : UInt64
  size_le' : (word >>> UInt64.ofNat (n * Bits.bits α)).toNat ≤ n
  clean : (word &&& Bits.low (n * Bits.bits α)).toNat < 2 ^ ((word >>> UInt64.ofNat (n * Bits.bits α)).toNat * Bits.bits α)
  fits : n * Bits.bits α + UFin.width (n + 1) ≤ 64 ∧ n ≤ 64

namespace PackedArray

open Bits

variable {α β : Type} [Bits α] [Bits β] {n m : Nat}

/-- The array fits in a word. Lean finds this for bounds that are written out. -/
class Fits (α : Type) [Bits α] (n : Nat) : Prop where
  fits : n * bits α + UFin.width (n + 1) ≤ 64 ∧ n ≤ 64

instance [h : Bits.Same (Nat.ble (n * bits α + UFin.width (n + 1)) 64) true] [h' : Bits.Same (Nat.ble n 64) true] : Fits α n :=
  ⟨Nat.le_of_ble_eq_true h.out, Nat.le_of_ble_eq_true h'.out⟩

/-- The number of elements, as a machine word. -/
@[inline] def usize (a : PackedArray α n) : UInt64 := a.word >>> UInt64.ofNat (n * bits α)
@[inline] def size (a : PackedArray α n) : Nat := a.usize.toNat
@[simp] theorem toNat_usize {a : PackedArray α n} : a.usize.toNat = a.size := rfl

/-- The bits of the elements. -/
@[inline] def elems (a : PackedArray α n) : UInt64 := a.word &&& low (n * bits α)

theorem ext_word {a b : PackedArray α n} (h : a.word = b.word) : a = b := by cases a; cases b; cases h; rfl

theorem size_le {a : PackedArray α n} : a.size ≤ n := a.size_le'

theorem size_lt {a : PackedArray α n} : a.size < 2 ^ 64 := a.usize.toNat_lt

theorem elems_lt {a : PackedArray α n} : a.elems.toNat < 2 ^ (a.size * bits α) := a.clean

/-! ## The word -/

/-- `e` and `s` can be the elements and the size. -/
structure Ok (α : Type) [Bits α] (n : Nat) (e s : UInt64) : Prop where
  size : s.toNat ≤ n
  elems : e.toNat < 2 ^ (s.toNat * bits α)

theorem off_lt (fits : n * bits α + UFin.width (n + 1) ≤ 64 ∧ n ≤ 64) {i : Nat} (h : i ≤ n) : i * bits α < 64 := by
  have := (UFin.width_bounds (n + 1)).1
  have := Nat.mul_le_mul_right (bits α) h
  omega

theorem parts {e s : UInt64} (fits : n * bits α + UFin.width (n + 1) ≤ 64 ∧ n ≤ 64) (h : Ok α n e s) :
    (e ||| (s <<< UInt64.ofNat (n * bits α))) >>> UInt64.ofNat (n * bits α) = s ∧
    (e ||| (s <<< UInt64.ofNat (n * bits α))) &&& low (n * bits α) = e := by
  have ho := off_lt fits (Nat.le_refl n)
  have he : e.toNat < 2 ^ (n * bits α) := Nat.lt_of_lt_of_le h.elems (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h.size))
  have hs : s.toNat < 2 ^ UFin.width (n + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le h.size) (UFin.le_width (by omega))
  constructor
  · refine Bits.ext fun i hi => ?_
    rw [testBit_shr ho, UInt64.toNat_or, Nat.testBit_or, testBit_of_lt he (by omega), testBit_shl ho]
    by_cases h : n * bits α + i < 64
    · simp [h]
    · simp [h, testBit_of_lt hs (show UFin.width (n + 1) ≤ i by omega)]
  · refine Bits.ext fun i hi => ?_
    rw [UInt64.toNat_and, Nat.testBit_and, testBit_low (by omega), UInt64.toNat_or, Nat.testBit_or, testBit_shl ho]
    by_cases h : i < n * bits α
    · simp [h, show ¬ n * bits α ≤ i by omega]
    · simp [h, testBit_of_lt he (by omega : n * bits α ≤ i)]

/-- The array with the elements `e` and the size `s`. -/
@[inline] def mk' (e s : UInt64) (fits : n * bits α + UFin.width (n + 1) ≤ 64 ∧ n ≤ 64) (h : Ok α n e s) : PackedArray α n :=
  ⟨e ||| (s <<< UInt64.ofNat (n * bits α)), by rw [(parts fits h).1]; exact h.size,
    by rw [(parts fits h).1, (parts fits h).2]; exact h.elems, fits⟩

@[simp] theorem usize_mk' {e s : UInt64} {fits} {h : Ok α n e s} : (mk' e s fits h).usize = s := (parts fits h).1
@[simp] theorem size_mk' {e s : UInt64} {fits} {h : Ok α n e s} : (mk' e s fits h).size = s.toNat := congrArg _ (parts fits h).1
@[simp] theorem elems_mk' {e s : UInt64} {fits} {h : Ok α n e s} : (mk' e s fits h).elems = e := (parts fits h).2

theorem ok (a : PackedArray α n) : Ok α n a.elems a.usize := ⟨a.size_le, a.elems_lt⟩

theorem mk'_elems (a : PackedArray α n) : mk' a.elems a.usize a.fits a.ok = a := by
  have ho := off_lt a.fits (Nat.le_refl n)
  refine ext_word (Bits.ext fun i hi => ?_)
  show (a.elems ||| (a.usize <<< UInt64.ofNat (n * bits α))).toNat.testBit i = _
  rw [UInt64.toNat_or, Nat.testBit_or, testBit_shl ho, elems, usize, testBit_shr ho, UInt64.toNat_and, Nat.testBit_and, testBit_low (by omega)]
  by_cases h : i < n * bits α
  · simp [h, show ¬ n * bits α ≤ i by omega]
  · simp [h, hi, show n * bits α ≤ i by omega, show n * bits α + (i - n * bits α) = i by omega]

/-- `k` ones, for a machine word below 64. -/
@[inline] def ones (k : UInt64) : UInt64 := (1 <<< k) - 1

theorem testBit_ones {k : UInt64} (h : k.toNat < 64) {i : Nat} : (ones k).toNat.testBit i = decide (i < k.toNat) := by
  have : ones k = low k.toNat := by rw [ones, low, ite_eq_left h, UInt64.ofNat_toNat]
  rw [this, testBit_low (by omega)]

/-- The first bit of element `i`, or the end of the last element. -/
@[inline] def off (α : Type) [Bits α] (i : UInt64) : UInt64 := i * UInt64.ofNat (bits α)

theorem toNat_off (fits : n * bits α + UFin.width (n + 1) ≤ 64 ∧ n ≤ 64) {i : UInt64} (h : i.toNat ≤ n) : (off α i).toNat = i.toNat * bits α := by
  have := off_lt fits h
  rw [off, UInt64.toNat_mul, toNat_small bits_le, Nat.mod_eq_of_lt (by omega)]

/-- Element `i` of the elements `e`. -/
@[inline] def item (α : Type) [Bits α] (e i : UInt64) : α := ofWord (field e (off α i) (bits α))

theorem item_congr (fits : n * bits α + UFin.width (n + 1) ≤ 64 ∧ n ≤ 64) {e e' i i' : UInt64} (hi : i.toNat < n) (hi' : i'.toNat < n)
    (h : ∀ k < bits α, e.toNat.testBit (i.toNat * bits α + k) = e'.toNat.testBit (i'.toNat * bits α + k)) : item α e i = item α e' i' := by
  refine congrArg ofWord (Bits.ext fun k hk => ?_)
  rw [testBit_field (by rw [toNat_off fits (by omega)]; exact off_lt fits (by omega)) bits_le,
    testBit_field (by rw [toNat_off fits (by omega)]; exact off_lt fits (by omega)) bits_le, toNat_off fits (by omega), toNat_off fits (by omega)]
  by_cases hk : k < bits α
  · rw [h k hk]
  · simp [hk]

/-- `i * b + k` is inside the elements below `s`. -/
theorem inside {i k s b : Nat} (hi : i < s) (hk : k < b) : i * b + k < s * b := by
  have := Nat.mul_le_mul_right b (show i + 1 ≤ s from hi)
  rw [Nat.succ_mul] at this; omega

/-! ## Reading -/

/-- Element `i`, for a machine-word index below the size. -/
@[inline] def uget (a : PackedArray α n) (i : UInt64) : α := item α a.word i

theorem uget_eq {a : PackedArray α n} {i : UInt64} (h : i.toNat < n) : a.uget i = item α a.elems i := by
  have := off_lt a.fits (Nat.le_refl n)
  refine item_congr a.fits h h fun k hk => ?_
  rw [elems, UInt64.toNat_and, Nat.testBit_and, testBit_low (by omega)]
  simp [inside h hk]

/-- The elements, as an array of Lean. -/
def toArray (a : PackedArray α n) : Array α := Array.ofFn fun i : Fin a.size => a.uget (UInt64.ofNat i)

@[simp, grind =] theorem size_toArray {a : PackedArray α n} : a.toArray.size = a.size := by simp [toArray]

@[inline] def get (a : PackedArray α n) (i : Nat) (_ : i < a.size) : α := a.uget (UInt64.ofNat i)

@[inline] instance : GetElem? (PackedArray α n) Nat α fun a i => i < a.size where
  getElem := get
  getElem? a i := if h : i < a.size then some (a.get i h) else none
  getElem! a i := if h : i < a.size then a.get i h else default

instance : LawfulGetElem (PackedArray α n) Nat α fun a i => i < a.size where
  getElem?_def v i inst := by cases inst <;> rename_i h <;> simp only [h, dite_true, dite_false] <;> (first | exact dite_eq_left h | exact dite_eq_right h)
  getElem!_def v i := by show dite .. = _; split <;> rename_i h <;> simp only [getElem?, h, dite_true, dite_false] <;> rfl

@[simp, grind =] theorem getElem_toArray {a : PackedArray α n} {i : Nat} (h : i < a.toArray.size) : a.toArray[i] = a[i]'(size_toArray (a := a) ▸ h) := by
  simp only [toArray, Array.getElem_ofFn]; rfl

@[inline] def isEmpty (a : PackedArray α n) : Bool := a.usize == 0
@[inline] def back? (a : PackedArray α n) : Option α := if a.isEmpty then none else some (a.uget (a.usize - 1))
@[inline] def toList (a : PackedArray α n) : List α := a.toArray.toList

/-- Two arrays are the same when their elements are, for a type where each value has only one word. -/
theorem toArray_eq_of {a : PackedArray α n} {xs : Array α} (hs : a.size = xs.size)
    (h : ∀ (i : UInt64) (hi : i.toNat < a.size), item α a.elems i = xs[i.toNat]'(hs ▸ hi)) : a.toArray = xs := by
  refine Array.ext (size_toArray.trans hs) fun i h1 h2 => ?_
  have h1 : i < a.size := size_toArray (a := a) ▸ h1
  have e : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h1 size_lt)
  simp only [toArray, Array.getElem_ofFn]
  rw [uget_eq (by rw [e]; exact Nat.lt_of_lt_of_le h1 a.size_le), h _ (by rw [e]; exact h1)]
  simp only [e]

theorem item_eq {a : PackedArray α n} {i : UInt64} (h : i.toNat < a.size) : item α a.elems i = a.toArray[i.toNat]'(size_toArray (a := a).symm ▸ h) := by
  simp only [toArray, Array.getElem_ofFn, UInt64.ofNat_toNat]
  exact (uget_eq (Nat.lt_of_lt_of_le h a.size_le)).symm

/-! ## Editing -/

@[inline] def emptyWith (fits : n * bits α + UFin.width (n + 1) ≤ 64 ∧ n ≤ 64) : PackedArray α n := mk' 0 0 fits ⟨Nat.zero_le _, by simp⟩

@[inline] instance [Fits α n] : EmptyCollection (PackedArray α n) := ⟨emptyWith Fits.fits⟩
@[inline] instance [Fits α n] : Inhabited (PackedArray α n) := ⟨∅⟩

@[simp, grind =] theorem toArray_empty [Fits α n] : (∅ : PackedArray α n).toArray = #[] := by
  apply Array.eq_empty_of_size_eq_zero
  rw [size_toArray]; exact size_mk' (h := ⟨Nat.zero_le _, by simp⟩)

theorem ok_join (fits : n * bits α + UFin.width (n + 1) ≤ 64 ∧ n ≤ 64) {e s e' s' : UInt64} (h : Ok α n e s) (h' : Ok α n e' s')
    (hn : s.toNat + s'.toNat ≤ n) : (s + s').toNat = s.toNat + s'.toNat ∧ Ok α n (e ||| (e' <<< off α s)) (s + s') := by
  have hs : (s + s').toNat = s.toNat + s'.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have ho := toNat_off fits h.size
  have := off_lt fits h.size
  refine ⟨hs, by omega, lt_of_testBit fun i hi => ?_⟩
  rw [hs, Nat.add_mul] at hi
  rw [UInt64.toNat_or, Nat.testBit_or, testBit_of_lt h.elems (by omega), testBit_shlU (by omega), ho, testBit_of_lt h'.elems (by omega)]
  simp

theorem item_join (fits : n * bits α + UFin.width (n + 1) ≤ 64 ∧ n ≤ 64) {e s e' s' : UInt64} (h : Ok α n e s)
    (hn : s.toNat + s'.toNat ≤ n) {i : UInt64} (hi : i.toNat < s.toNat + s'.toNat) :
    item α (e ||| (e' <<< off α s)) i = if i.toNat < s.toNat then item α e i else item α e' (i - s) := by
  have ho := toNat_off fits h.size
  have h1 := off_lt fits h.size
  have h2 := off_lt fits (Nat.le_refl n)
  split
  · rename_i h'
    refine item_congr fits (by omega) (by omega) fun k hk => ?_
    have := inside h' hk
    rw [UInt64.toNat_or, Nat.testBit_or, testBit_shlU (by omega), ho]
    simp [show ¬ s.toNat * bits α ≤ i.toNat * bits α + k by omega]
  · rename_i h'
    have e1 : (i - s).toNat = i.toNat - s.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    refine item_congr fits (by omega) (by omega) fun k hk => ?_
    have h3 := inside (show i.toNat < n by omega) hk
    have h4 := Nat.mul_le_mul_right (bits α) (show s.toNat ≤ i.toNat by omega)
    rw [UInt64.toNat_or, Nat.testBit_or, testBit_of_lt h.elems (by omega), testBit_shlU (by omega), ho, e1, Nat.sub_mul]
    simp [show i.toNat * bits α + k < 64 by omega, show s.toNat * bits α ≤ i.toNat * bits α + k by omega,
      show i.toNat * bits α + k - s.toNat * bits α = i.toNat * bits α - s.toNat * bits α + k by omega]

theorem ok_one {x : α} (h : 0 < n) : Ok α n (toWord x) 1 := ⟨h, by simpa using toWord_lt x⟩

theorem item_one {x : α} : item α (toWord x) 0 = x := by
  refine Eq.trans (congrArg ofWord (Bits.ext fun k hk => ?_)) (ofWord_toWord x)
  rw [testBit_field (by simp [off]) bits_le]
  by_cases hk : k < bits α
  · simp [hk, off]
  · simp [hk, testBit_of_lt (toWord_lt x) (by omega : bits α ≤ k)]

/-- Add `x` at the end, where there is room. -/
@[inline] def push (a : PackedArray α n) (x : α) (h : a.size < n) : PackedArray α n :=
  mk' (a.elems ||| (toWord x <<< off α a.usize)) (a.usize + 1) a.fits (ok_join a.fits a.ok (ok_one (by omega)) h).2

@[simp, grind =] theorem toArray_push {a : PackedArray α n} {x : α} {h : a.size < n} : (a.push x h).toArray = a.toArray.push x := by
  have hs : (a.usize + 1).toNat = a.size + 1 := (ok_join a.fits a.ok (ok_one (x := x) (by omega)) h).1
  have hs : (a.push x h).size = a.size + 1 := size_mk'.trans hs
  refine toArray_eq_of (by rw [Array.size_push, size_toArray]; exact hs) fun i hi => ?_
  rw [hs] at hi
  refine (congrArg (item α · i) elems_mk').trans ((item_join a.fits a.ok (s' := 1) h hi).trans ?_)
  rw [Array.getElem_push, toNat_usize]
  by_cases h' : i.toNat < a.size
  · rw [ite_eq_left h', dite_eq_left (by simpa using h')]; exact item_eq h'
  · rw [ite_eq_right h', dite_eq_right (by simpa using h'), show i - a.usize = 0 from UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [toNat_usize]; omega)), toNat_usize]
      show _ = 0
      omega)]
    exact item_one

/-- `b` after `a`, where there is room. -/
@[inline] def append (a : PackedArray α n) (b : PackedArray α m) (h : a.size + b.size ≤ n) : PackedArray α n :=
  mk' (a.elems ||| (b.elems <<< off α a.usize)) (a.usize + b.usize) a.fits (ok_join a.fits a.ok ⟨by have : b.usize.toNat = b.size := rfl; omega, b.elems_lt⟩ h).2

@[simp, grind =] theorem toArray_append {a : PackedArray α n} {b : PackedArray α m} {h : a.size + b.size ≤ n} :
    (a.append b h).toArray = a.toArray ++ b.toArray := by
  have hb : Ok α n b.elems b.usize := ⟨by rw [toNat_usize]; omega, b.elems_lt⟩
  have hs : (a.append b h).size = a.size + b.size := size_mk'.trans (ok_join a.fits a.ok hb h).1
  refine toArray_eq_of (by rw [Array.size_append, size_toArray, size_toArray]; exact hs) fun i hi => ?_
  rw [hs] at hi
  refine (congrArg (item α · i) elems_mk').trans ((item_join a.fits a.ok (s' := b.usize) h hi).trans ?_)
  rw [Array.getElem_append, toNat_usize]
  by_cases h' : i.toNat < a.size
  · rw [ite_eq_left h', dite_eq_left (by simpa using h')]; exact item_eq h'
  · have e : (i - a.usize).toNat = i.toNat - a.size := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [toNat_usize]; omega))
    rw [ite_eq_right h', dite_eq_right (by simpa using h'), item_eq (by omega)]
    simp only [e, size_toArray]

theorem toNat_index (a : PackedArray α n) {i : Nat} (h : i ≤ a.size) : (UInt64.ofNat i).toNat = i :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h size_lt)

theorem toNat_off_index (a : PackedArray α n) {i : Nat} (h : i ≤ a.size) : (off α (UInt64.ofNat i)).toNat = i * bits α ∧ i * bits α < 64 := by
  have := a.size_le
  have e := toNat_index a h
  exact ⟨(toNat_off a.fits (by omega)).trans (by rw [e]), off_lt a.fits (by omega)⟩

theorem ok_take (a : PackedArray α n) {k : Nat} (h : k < a.size) : Ok α n (a.elems &&& ones (off α (UInt64.ofNat k))) (UInt64.ofNat k) := by
  obtain ⟨h1, h2⟩ := toNat_off_index a (Nat.le_of_lt h)
  have := a.size_le
  rw [← h1] at h2
  refine ⟨by rw [toNat_index a (by omega)]; omega, lt_of_testBit fun i hi => ?_⟩
  rw [toNat_index a (by omega)] at hi
  rw [UInt64.toNat_and, Nat.testBit_and, testBit_ones h2]
  simp [show ¬ i < (off α (UInt64.ofNat k)).toNat by omega]

theorem toNat_sub_index (a : PackedArray α n) {k : Nat} (h : k ≤ a.size) : (a.usize - UInt64.ofNat k).toNat = a.size - k := by
  have e := toNat_index a h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [toNat_usize]; omega)), e, toNat_usize]

theorem ok_drop (a : PackedArray α n) {k : Nat} (h : k ≤ a.size) : Ok α n (a.elems >>> off α (UInt64.ofNat k)) (a.usize - UInt64.ofNat k) := by
  obtain ⟨h1, h2⟩ := toNat_off_index a h
  have := a.size_le
  refine ⟨by rw [toNat_sub_index a h]; omega, lt_of_testBit fun i hi => ?_⟩
  rw [toNat_sub_index a h, Nat.sub_mul] at hi
  have := Nat.mul_le_mul_right (bits α) h
  rw [testBit_shrU (by omega), h1]
  exact testBit_of_lt a.elems_lt (by omega)

theorem ok_set (a : PackedArray α n) {i : Nat} (x : α) (h : i < a.size) :
    Ok α n (setField a.elems (off α (UInt64.ofNat i)) (bits α) (toWord x)) a.usize := by
  obtain ⟨h1, h2⟩ := toNat_off_index a (Nat.le_of_lt h)
  refine ⟨a.size_le, lt_of_testBit fun j hj => ?_⟩
  have h3 := Nat.mul_le_mul_right (bits α) (show i + 1 ≤ a.size from h)
  rw [Nat.succ_mul] at h3
  rw [toNat_usize] at hj
  by_cases hj' : j < 64
  · rw [testBit_setField (by omega) bits_le (toWord_lt x) hj', ite_eq_right (by omega)]
    exact testBit_of_lt a.elems_lt hj
  · exact testBit_of_lt (UInt64.toNat_lt _) (by omega)

/-- The first `k` elements. -/
@[inline] def take (a : PackedArray α n) (k : Nat) : PackedArray α n :=
  if h : k < a.size then mk' (a.elems &&& ones (off α (UInt64.ofNat k))) (UInt64.ofNat k) a.fits (ok_take a h) else a

/-- The elements from number `k` on. -/
@[inline] def drop (a : PackedArray α n) (k : Nat) : PackedArray α n :=
  if h : k ≤ a.size then mk' (a.elems >>> off α (UInt64.ofNat k)) (a.usize - UInt64.ofNat k) a.fits (ok_drop a h) else emptyWith a.fits

theorem size_take {a : PackedArray α n} {k : Nat} : (a.take k).size = min k a.size := by
  unfold take
  split
  · rename_i h; rw [size_mk', toNat_index a (by omega)]; omega
  · omega

@[simp, grind =] theorem toArray_take {a : PackedArray α n} {k : Nat} : (a.take k).toArray = a.toArray.take k := by
  by_cases h : k < a.size
  · refine toArray_eq_of (by rw [size_take]; simp) fun i hi => ?_
    rw [size_take] at hi
    have hi' : i.toNat < k := by omega
    obtain ⟨h1, h2⟩ := toNat_off_index a (Nat.le_of_lt h)
    have := a.size_le
    simp only [take, dite_eq_left h, elems_mk']
    refine (item_congr a.fits (by omega) (e' := a.elems) (i' := i) (by omega) fun j hj => ?_).trans ((item_eq (a := a) (i := i) (by omega)).trans (by simp))
    have := inside hi' hj
    rw [UInt64.toNat_and, Nat.testBit_and, testBit_ones (by omega), h1]
    simp [this]
  · have : a.take k = a := by unfold take; rw [dite_eq_right h]
    rw [this, Array.take_eq_extract, Array.extract_eq_self_of_le (by rw [size_toArray]; omega)]

theorem size_drop {a : PackedArray α n} {k : Nat} : (a.drop k).size = a.size - k := by
  unfold drop
  split
  · rename_i h; rw [size_mk', toNat_sub_index a h]
  · rw [emptyWith, size_mk', UInt64.toNat_zero]; omega

@[simp, grind =] theorem toArray_drop {a : PackedArray α n} {k : Nat} : (a.drop k).toArray = a.toArray.drop k := by
  refine toArray_eq_of (by rw [size_drop]; simp) fun i hi => ?_
  rw [size_drop] at hi
  have h : k ≤ a.size := by omega
  obtain ⟨h1, h2⟩ := toNat_off_index a h
  have := a.size_le
  have e : (i + UInt64.ofNat k).toNat = i.toNat + k := by
    rw [UInt64.toNat_add, toNat_index a h, Nat.mod_eq_of_lt]; have := size_lt (a := a); omega
  simp only [drop, dite_eq_left h, elems_mk']
  refine (item_congr a.fits (by omega) (e' := a.elems) (i' := i + UInt64.ofNat k) (by omega) fun j hj => ?_).trans
    ((item_eq (a := a) (i := i + UInt64.ofNat k) (by omega)).trans ?_)
  · rw [testBit_shrU (by omega), h1, e, Nat.add_mul]; congr 1; omega
  · simp [e, Nat.add_comm]

@[inline] def pop (a : PackedArray α n) : PackedArray α n := a.take (a.size - 1)

@[simp, grind =] theorem toArray_pop {a : PackedArray α n} : a.pop.toArray = a.toArray.pop := by
  rw [pop, toArray_take]
  apply Array.ext <;> simp

/-- Replace element `i`. -/
@[inline] def set (a : PackedArray α n) (i : Nat) (x : α) (h : i < a.size) : PackedArray α n :=
  mk' (setField a.elems (off α (UInt64.ofNat i)) (bits α) (toWord x)) a.usize a.fits (ok_set a x h)

@[simp, grind =] theorem toArray_set {a : PackedArray α n} {i : Nat} {x : α} {h : i < a.size} :
    (a.set i x h).toArray = a.toArray.set i x (by simpa using h) := by
  have hs : (a.set i x h).size = a.size := size_mk'
  obtain ⟨h1, h2⟩ := toNat_off_index a (Nat.le_of_lt h)
  have := a.size_le
  refine toArray_eq_of (by simp [hs]) fun j hj => ?_
  rw [hs] at hj
  have h3 := off_lt a.fits (show j.toNat + 1 ≤ n by omega)
  rw [Nat.succ_mul] at h3
  refine (congrArg (item α · j) elems_mk').trans ?_
  rw [Array.getElem_set]
  split
  · rename_i e; subst e
    refine Eq.trans (congrArg ofWord (Bits.ext fun k hk => ?_)) (ofWord_toWord x)
    rw [testBit_field (by rw [toNat_off a.fits (by omega)]; omega) bits_le, toNat_off a.fits (by omega)]
    by_cases hk' : k < bits α
    · rw [testBit_setField (by omega) bits_le (toWord_lt x) (by omega), h1, ite_eq_left (by omega)]
      simp [hk']
    · simp [hk', testBit_of_lt (toWord_lt x) (by omega : bits α ≤ k)]
  · rename_i e
    refine (item_congr a.fits (by omega) (i' := j) (by omega) fun k hk => ?_).trans (item_eq hj)
    rw [testBit_setField (by omega) bits_le (toWord_lt x) (by omega), h1, ite_eq_right]
    rcases Nat.lt_or_gt_of_ne e with h5 | h5
    · have := Nat.mul_le_mul_right (bits α) (show i + 1 ≤ j.toNat from h5)
      rw [Nat.succ_mul] at this; omega
    · have := inside h5 hk; omega

/-! ## The interface of `Array` for arrays that may be full, or indices that may be out of range -/

/-- Lean's way to say that something must not happen: a message, and `a` as it was. -/
@[noinline] def full (a : PackedArray α n) : PackedArray α n :=
  have : Inhabited (PackedArray α n) := ⟨a⟩
  panic! s!"a `PackedArray` has room for {n} elements and not for more"

@[simp] theorem full_eq {a : PackedArray α n} : a.full = a := rfl

/-- `push`. In a full array it changes nothing and prints a message. -/
@[inline] def push! (a : PackedArray α n) (x : α) : PackedArray α n := if h : a.size < n then a.push x h else a.full

@[grind =] theorem toArray_push! {a : PackedArray α n} {x : α} (h : a.size < n) : (a.push! x).toArray = a.toArray.push x := by
  rw [push!, dite_eq_left h, toArray_push]

/-- `append`. If the two do not fit, it changes nothing and prints a message. -/
@[inline] def append! (a : PackedArray α n) (b : PackedArray α m) : PackedArray α n := if h : a.size + b.size ≤ n then a.append b h else a.full

@[grind =] theorem toArray_append! {a : PackedArray α n} {b : PackedArray α m} (h : a.size + b.size ≤ n) :
    (a.append! b).toArray = a.toArray ++ b.toArray := by
  rw [append!, dite_eq_left h, toArray_append]

@[inline] def setIfInBounds (a : PackedArray α n) (i : Nat) (x : α) : PackedArray α n := if h : i < a.size then a.set i x h else a

@[simp, grind =] theorem toArray_setIfInBounds {a : PackedArray α n} {i : Nat} {x : α} :
    (a.setIfInBounds i x).toArray = a.toArray.setIfInBounds i x := by
  unfold setIfInBounds
  split
  · rename_i h; rw [toArray_set, Array.setIfInBounds, dite_eq_left (by simpa using h)]
  · rename_i h; rw [Array.setIfInBounds, dite_eq_right (by simpa using h)]

@[inline] def modify (a : PackedArray α n) (i : Nat) (f : α → α) : PackedArray α n :=
  if h : i < a.size then a.set i (f (a.get i h)) h else a

@[simp, grind =] theorem getElem?_eq {a : PackedArray α n} {i : Nat} : a[i]? = a.toArray[i]? := by
  by_cases h : i < a.size
  · rw [getElem?_pos a i h, getElem?_pos a.toArray i (by simpa using h), getElem_toArray]
  · rw [getElem?_neg a i h, getElem?_neg a.toArray i (by simpa using h)]

@[simp, grind =] theorem isEmpty_eq {a : PackedArray α n} : a.isEmpty = a.toArray.isEmpty := by
  rw [Array.isEmpty, size_toArray, isEmpty, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← toNat_usize, ← UInt64.toNat_inj]; rfl

@[simp, grind =] theorem back?_eq {a : PackedArray α n} : a.back? = a.toArray.back? := by
  unfold back?
  rw [isEmpty_eq, Array.back?_eq_getElem?, size_toArray]
  split
  · rename_i h; rw [Array.isEmpty_iff.mp h] at *; simp
  · rename_i h
    have h : 0 < a.size := by
      rw [Array.isEmpty_iff_size_eq_zero, size_toArray] at h; omega
    have e : (a.usize - 1).toNat = a.size - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [toNat_usize]; exact h))
    rw [getElem?_pos a.toArray (a.size - 1) (by simp; omega)]
    congr 1
    simp only [toArray, Array.getElem_ofFn]
    rw [← e, UInt64.ofNat_toNat]

/-! ## Loops -/

@[inline] def range (a : PackedArray α n) : UFin.Range n := ⟨a.usize, a.size_le⟩

theorem toList_eq {a : PackedArray α n} : a.toArray.toList = a.range.toList.map fun i => a.uget i.val := by
  refine List.ext_getElem (by simp [UFin.Range.length_toList, range]) fun i h1 h2 => ?_
  rw [List.getElem_map, Array.getElem_toList]
  have e := UFin.Range.getElem_toList (r := a.range) (i := i) (by simpa using h2)
  simp only [toArray, Array.getElem_ofFn]
  exact congrArg a.uget (UInt64.toNat_inj.mp ((UInt64.toNat_ofNat_of_lt' (by have := size_lt (a := a); simp at h1; simp [UInt64.size]; omega)).trans e.symm))

@[inline] instance {m : Type → Type} [Monad m] : ForIn m (PackedArray α n) α := ⟨fun a b f => ForIn.forIn a.range b fun i b => f (a.uget i.val) b⟩

/-- `for x in a` visits the elements in order. -/
theorem forIn_eq_forIn_toArray {m : Type → Type} {γ : Type} [Monad m] [LawfulMonad m] {a : PackedArray α n} {f : α → γ → m (ForInStep γ)} {b : γ} :
    ForIn.forIn a b f = ForIn.forIn a.toArray b f := by
  rw [← Array.forIn_toList, toList_eq, List.forIn_map]
  exact UFin.Range.forIn_eq_forIn_toList

@[inline] def foldl {γ : Type} (f : γ → α → γ) (b : γ) (a : PackedArray α n) : γ := Id.run (ForIn.forIn a b fun x b => pure (.yield (f b x)))

@[simp, grind =] theorem foldl_eq {γ : Type} {f : γ → α → γ} {b : γ} {a : PackedArray α n} : a.foldl f b = a.toArray.foldl f b := by
  rw [foldl, forIn_eq_forIn_toArray]; simp

@[inline] def any (a : PackedArray α n) (p : α → Bool) : Bool := a.range.any fun i => p (a.uget i.val)
@[inline] def all (a : PackedArray α n) (p : α → Bool) : Bool := !a.any fun x => !p x
@[inline] def contains [BEq α] (a : PackedArray α n) (x : α) : Bool := a.any (x == ·)
@[inline] def countP (p : α → Bool) (a : PackedArray α n) : Nat := a.range.countP fun i => p (a.uget i.val)

@[simp, grind =] theorem any_eq {a : PackedArray α n} {p : α → Bool} : a.any p = a.toArray.any p := by
  rw [any, UFin.Range.any_eq_any_toList, ← Array.any_toList, toList_eq, List.any_map]; rfl

@[simp, grind =] theorem all_eq {a : PackedArray α n} {p : α → Bool} : a.all p = a.toArray.all p := by
  rw [all, any_eq, ← Array.any_toList, ← Array.all_toList, List.all_eq_not_any_not]

@[simp, grind =] theorem contains_eq [BEq α] {a : PackedArray α n} {x : α} : a.contains x = a.toArray.contains x := by
  rw [contains, any_eq, Array.contains_eq_any_beq]

@[simp, grind =] theorem countP_eq {a : PackedArray α n} {p : α → Bool} : a.countP p = a.toArray.countP p := by
  rw [countP, UFin.Range.countP_eq_countP_toList, ← Array.countP_toList, toList_eq, List.countP_map]; rfl

/-- The elements that satisfy `p`, in order. -/
@[inline] def filter (p : α → Bool) (a : PackedArray α n) : PackedArray α n :=
  a.foldl (fun b x => if p x then b.push! x else b) (emptyWith a.fits)

@[simp] theorem toArray_emptyWith {fits} : (emptyWith fits : PackedArray α n).toArray = #[] := by
  apply Array.eq_empty_of_size_eq_zero
  rw [size_toArray]; exact size_mk' (h := ⟨Nat.zero_le _, by simp⟩)

@[simp, grind =] theorem toArray_filter {p : α → Bool} {a : PackedArray α n} : (a.filter p).toArray = a.toArray.filter p := by
  rw [filter, foldl_eq, ← Array.foldl_toList, ← Array.toList_inj, Array.toList_filter]
  have key : ∀ (xs : List α) (b : PackedArray α n), b.size + xs.length ≤ n →
      (xs.foldl (fun b x => if p x then b.push! x else b) b).toArray.toList = b.toArray.toList ++ xs.filter p := by
    intro xs
    induction xs with
    | nil => intro b _; simp
    | cons x xs ih =>
      intro b h
      rw [List.length_cons] at h
      rw [List.foldl_cons]
      by_cases hp : p x
      · have e := toArray_push! (a := b) (x := x) (by omega)
        rw [ite_eq_left hp, ih _ (by rw [← size_toArray, e]; simp; omega), e]; simp [hp]
      · rw [ite_eq_right hp, ih _ (by omega)]; simp [hp]
  have h0 : (emptyWith a.fits : PackedArray α n).size = 0 := by rw [← size_toArray]; simp
  rw [key _ _ (by rw [h0]; simpa using a.size_le)]; simp

/-- Whether `b` starts with the elements of `a`. -/
@[inline] def isPrefixOf (a b : PackedArray α n) : Bool := (b.take a.size).word == a.word

theorem isPrefixOf_iff {a b : PackedArray α n} : a.isPrefixOf b = true ↔ b.take a.size = a := by
  rw [isPrefixOf, beq_iff_eq]; exact ⟨ext_word, congrArg _⟩

/-! ## The array as a field -/

@[inline] instance : DecidableEq (PackedArray α n) := fun a b => decidable_of_iff (a.word = b.word) ⟨ext_word, congrArg _⟩

@[inline] instance : Hashable (PackedArray α n) := ⟨fun a => hash a.word⟩

instance [Repr α] : Repr (PackedArray α n) := ⟨fun a p => reprPrec a.toArray p⟩
instance [ToString α] : ToString (PackedArray α n) := ⟨fun a => toString a.toArray⟩

/-- The size that a word gives, or 0 if it is too large. -/
@[inline] def sizeOf (α : Type) [Bits α] (n : Nat) (w : UInt64) : UInt64 :=
  let s := w >>> UInt64.ofNat (n * bits α)
  if s ≤ UInt64.ofNat n then s else 0

theorem sizeOf_le (fits : n * bits α + UFin.width (n + 1) ≤ 64 ∧ n ≤ 64) {w : UInt64} : (sizeOf α n w).toNat ≤ n := by
  unfold sizeOf
  dsimp only
  split
  · rename_i h
    rwa [UInt64.le_iff_toNat_le, toNat_small fits.2] at h
  · exact Nat.zero_le _

theorem ok_decode (fits : n * bits α + UFin.width (n + 1) ≤ 64 ∧ n ≤ 64) {w : UInt64} : Ok α n (w &&& ones (off α (sizeOf α n w))) (sizeOf α n w) := by
  have h := sizeOf_le (α := α) fits (w := w)
  have := off_lt fits h
  refine ⟨h, lt_of_testBit fun i hi => ?_⟩
  rw [UInt64.toNat_and, Nat.testBit_and, testBit_ones (by rw [toNat_off fits h]; omega), toNat_off fits h]
  simp [show ¬ i < (sizeOf α n w).toNat * bits α by omega]

@[inline] def decode [fits : Fits α n] (w : UInt64) : PackedArray α n :=
  mk' (w &&& ones (off α (sizeOf α n w))) (sizeOf α n w) fits.fits (ok_decode fits.fits)

@[inline] instance [fits : Fits α n] : Bits (PackedArray α n) where
  bits := n * bits α + UFin.width (n + 1)
  bits_le := fits.fits.1
  toWord := word
  ofWord := decode
  ofWord_toWord a := by
    have e : sizeOf α n a.word = a.usize := by
      unfold sizeOf
      exact ite_eq_left (UInt64.le_iff_toNat_le.mpr (by rw [toNat_small a.fits.2]; exact a.size_le))
    have ho := toNat_off a.fits a.size_le
    have h64 := off_lt a.fits a.size_le
    have h1 := Nat.mul_le_mul_right (bits α) a.size_le
    have h2 := a.fits
    rw [toNat_usize] at ho
    have e' : a.word &&& ones (off α a.usize) = a.elems := by
      refine Bits.ext fun i hi => ?_
      have h3 := testBit_of_lt a.elems_lt (i := i)
      rw [elems, UInt64.toNat_and, Nat.testBit_and, testBit_low (by omega)] at h3
      rw [elems, UInt64.toNat_and, UInt64.toNat_and, Nat.testBit_and, Nat.testBit_and, testBit_ones (by omega), testBit_low (by omega), ho]
      by_cases h : i < a.size * bits α
      · simp [h, show i < n * bits α by omega]
      · rw [h3 (by omega)]; simp [h]
    refine Eq.trans ?_ (mk'_elems a)
    simp only [decode, e, e']
  toWord_lt a := by
    refine lt_of_testBit fun i hi => ?_
    have ho := off_lt a.fits (Nat.le_refl n)
    have h := testBit_of_lt (Nat.lt_of_le_of_lt a.size_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (UFin.le_width (n := n + 1) (by have := a.fits.2; omega))))
      (show UFin.width (n + 1) ≤ i - n * bits α by omega)
    rw [usize, testBit_shr ho, show n * bits α + (i - n * bits α) = i by omega] at h
    exact h

end PackedArray
