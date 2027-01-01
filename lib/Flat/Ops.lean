module

public import Flat.Blocks

@[expose] public section

/-! # More operations of `Array` that the search uses

Each does on `FlatArray` what the function of the same name does on `Array`, and the theorem after it says so. -/

namespace FlatArray

open Flat Buf

variable {α β : Type} [Flat α] [Flat β]

/-! ## Folds -/

@[inline] def foldl {β : Type} (f : β → α → β) (b : β) (a : @& FlatArray α) : β := Id.run (forIn a b fun x b => pure (.yield (f b x)))

@[simp, grind =] theorem foldl_eq {β : Type} {f : β → α → β} {b : β} {a : FlatArray α} : a.foldl f b = a.toArray.foldl f b := by
  simp [foldl, forIn_eq_forIn_toArray]

/-! ## Making an array -/

@[inline] def ofFn {n : Nat} (f : Fin n → α) : FlatArray α := Nat.fold n (fun i h a => a.push (f ⟨i, h⟩)) (emptyWithCapacity n)

@[simp, grind =] theorem toArray_ofFn {n : Nat} {f : Fin n → α} : (ofFn f).toArray = Array.ofFn f := by
  have : ∀ (k : Nat) (hk : k ≤ n) (a : FlatArray α), (Nat.fold k (fun i h a => a.push (f ⟨i, by omega⟩)) a).toArray =
      a.toArray ++ Array.ofFn fun i : Fin k => f ⟨i, by omega⟩ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro hk a; rw [Nat.fold_succ, toArray_push, ih (by omega), Array.ofFn_succ, Array.append_push]; rfl
  rw [ofFn, this n (Nat.le_refl _)]; simp

/-! ## One array from another -/

/-- The elements from `start` up to and without `stop`. -/
@[specialize] def extract (a : @& FlatArray α) (start : Nat := 0) (stop : Nat := a.size) : FlatArray α :=
  let n := min stop a.size - start
  if h : Fits a.bytes ∧ 0 < n then ⟨a.sliceBytes start n, (slice_ok h.1.lt (by omega)).1⟩
  else ofFn fun i : Fin n => a[start + i.1]'(by have := i.2; omega)

@[simp, grind =] theorem toArray_extract {a : FlatArray α} {start stop : Nat} : (a.extract start stop).toArray = a.toArray.extract start stop := by
  unfold extract
  dsimp only
  split
  · rename_i h
    obtain ⟨_, h2, h3⟩ := slice_ok h.1.lt (show start + (min stop a.size - start) ≤ a.size by omega)
    refine toArray_eq (h2.trans (by simp)) fun i hi => ?_
    rw [Array.size_extract, size_toArray] at hi
    rw [Array.getElem_extract]
    exact (h3 i hi).trans (item_eq (by omega))
  · rw [toArray_ofFn]
    apply Array.ext
    · simp
    · intro i h1 h2; simp

/-! ## Questions -/

@[simp, grind =] theorem getElem?_toArray {a : FlatArray α} {i : Nat} : a.toArray[i]? = a[i]? := by
  by_cases h : i < a.size
  · rw [getElem?_pos a.toArray i (by simpa using h), getElem?_pos a i h, getElem_toArray]
  · rw [getElem?_neg a.toArray i (by simpa using h), getElem?_neg a i h]

/-! ## Edits in place -/

theorem popped (a : FlatArray α) (hf : a.bytes.size < USize.size) :
    WF α (setW a.bytes 0 (UInt64.ofNat (a.size - 1))) ∧ count α (setW a.bytes 0 (UInt64.ofNat (a.size - 1))) = a.size - 1 := by
  have h1 := cap_congr (α := α) (size_setW a.bytes 0 (UInt64.ofNat (a.size - 1)))
  have h2 := a.wf.size
  have h3 := a.size_lt hf
  have h4 := USize.size_le_uint64Size
  have h5 := a.wf.le
  rw [← size_eq] at h5
  have hn : count α (setW a.bytes 0 (UInt64.ofNat (a.size - 1))) = a.size - 1 := by
    rw [count_eq (by rw [size_setW]; exact hf), W_setW _ (by omega), ite_eq_left rfl, UInt64.toNat_ofNat_of_lt' (by omega)]
  refine ⟨⟨by rw [size_setW, h1, h2], by omega, fun h => absurd (by rw [size_setW]; exact hf) h, fun i hi => ?_⟩, hn⟩
  exact (a.wf.clean i (by rw [← size_eq]; omega)).congr fun k hk => by rw [W_setW _ (by omega), ite_eq_right (by unfold offset; omega)]

theorem pop_word {a : FlatArray α} (h : 0 < countU a.wf) : (countU a.wf).toUInt64 - 1 = UInt64.ofNat (a.size - 1) := by
  have hf := (lt_countU a.wf h).1
  have h1 := lt_size h
  have h2 := a.size_lt hf
  have h3 := USize.size_le_uint64Size
  have e : (countU a.wf).toUInt64.toNat = a.size := by rw [USize.toNat_toUInt64, countU_toNat a.wf hf, size_eq]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e]; exact h1)), e, UInt64.toNat_ofNat_of_lt' (by omega)]
  rfl

/-- `pop` for a block that exists only in the logic. -/
@[noinline] def popSlow (a : FlatArray α) : FlatArray α := if a.size = 0 then a else a.extract 0 (a.size - 1)

/-- Without the last element. The room stays. -/
@[inline] def pop (a : FlatArray α) : FlatArray α :=
  if h : 0 < countU a.wf then
    have hf := (lt_countU a.wf h).1
    ⟨Flat.setU a.bytes 0 ((countU a.wf).toUInt64 - 1) hf (by have := a.wf.size; simp; omega), by
      rw [setU_eq, pop_word h]; exact (a.popped hf).1⟩
  else a.popSlow

@[simp, grind =] theorem toArray_pop {a : FlatArray α} : a.pop.toArray = a.toArray.pop := by
  have slow : a.popSlow.toArray = a.toArray.pop := by
    unfold popSlow
    split
    · rename_i h; rw [Array.eq_empty_of_size_eq_zero (xs := a.toArray) (by simpa using h)]; rfl
    · rw [toArray_extract, Array.extract_eq_pop]; simp
  unfold pop
  split
  · rename_i h
    have hf := (lt_countU a.wf h).1
    have h0 := lt_size h
    generalize hb : (FlatArray.mk _ _ : FlatArray α) = b
    have hb : b.bytes = setW a.bytes 0 (UInt64.ofNat (a.size - 1)) := by rw [← hb, ← pop_word h]; simp only [setU_eq]; rfl
    have hn : b.size = a.size - 1 := by rw [size_eq, hb]; exact (a.popped hf).2
    apply Array.ext
    · simp [hn]
    · intro i h1 h2
      simp only [getElem_toArray, Array.getElem_pop, getElem_eq, hb]
      refine item_congr fun j h3 _ => ?_
      rw [W_setW _ (by have := a.wf.size; omega), ite_eq_right (by unfold offset at h3; omega)]
  · exact slow

/-! ## Parts -/

@[inline] def back (a : @& FlatArray α) (h : 0 < a.size := by get_elem_tactic) : α := a[a.size - 1]

@[simp, grind =] theorem back_eq {a : FlatArray α} {h : 0 < a.size} : a.back h = a.toArray.back (by simpa using h) := by simp [back, Array.back]

/-! ## Sizes and elements

`toArray` turns every question into one about an ordinary array. For a proof that speaks of `a[i]` and `a.size` only, here are the answers without it. -/

section
variable {a b : FlatArray α} {i j n : Nat} {x : α} {f : α → α}

@[simp, grind =] theorem size_set! : (a.set! i x).size = a.size := by rw [← size_toArray]; simp

@[grind =] theorem getElem?_set! : (a.set! i x)[j]? = if i = j then if i < a.size then some x else none else a[j]? := by
  simp only [← getElem?_toArray]; simp [Array.getElem?_setIfInBounds]

variable [Inhabited α]

@[grind =] theorem getElem!_set! : (a.set! i x)[j]! = if i = j ∧ i < a.size then x else a[j]! := by
  rw [getElem!_def, getElem?_set!, getElem!_def]
  by_cases e : i = j
  · subst e; by_cases h : i < a.size <;> simp [h]
  · simp [e]

end

end FlatArray
