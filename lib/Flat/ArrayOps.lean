module

public import Flat.Ops

@[expose] public section

/-! # More of the interface of `Array`

Shorter parts of an array, pairs of two arrays, searches for a place, and `for h : x in a`. As in `Flat.Ops`, a theorem for each says that it does
what the function of the same name does on `Array`. -/

namespace FlatArray

open Flat Buf

variable {α β γ : Type} [Flat α] [Flat β] [Flat γ] {m : Type → Type}

/-! ## Parts -/

@[inline] def take (a : @& FlatArray α) (n : Nat) : FlatArray α := a.extract 0 n
@[inline] def drop (a : @& FlatArray α) (n : Nat) : FlatArray α := a.extract n
@[inline] def back (a : @& FlatArray α) (h : 0 < a.size := by get_elem_tactic) : α := a[a.size - 1]
@[inline] def partition (p : α → Bool) (a : @& FlatArray α) : FlatArray α × FlatArray α := (a.filter p, a.filter fun x => !p x)
/-- Moves the later elements into a new array. -/
@[inline] def eraseIdx (a : @& FlatArray α) (i : Nat) (_h : i < a.size := by get_elem_tactic) : FlatArray α := a.take i ++ a.drop (i + 1)

@[simp, grind =] theorem toArray_take {a : FlatArray α} {n : Nat} : (a.take n).toArray = a.toArray.take n := toArray_extract
@[simp, grind =] theorem toArray_drop {a : FlatArray α} {n : Nat} : (a.drop n).toArray = a.toArray.drop n := by simp [drop]
@[simp, grind =] theorem back_eq {a : FlatArray α} {h : 0 < a.size} : a.back h = a.toArray.back (by simpa using h) := by simp [back, Array.back]
@[simp, grind =] theorem partition_eq {p : α → Bool} {a : FlatArray α} : a.partition p = (a.filter p, a.filter fun x => !p x) := rfl
@[simp, grind =] theorem toArray_eraseIdx {a : FlatArray α} {i : Nat} {h : i < a.size} : (a.eraseIdx i h).toArray = a.toArray.eraseIdx i (by simpa using h) := by
  rw [eraseIdx, toArray_append, toArray_take, toArray_drop]
  apply Array.toList_inj.mp
  simp [List.eraseIdx_eq_take_drop_succ, List.take_of_length_le]

/-! ## Edits that do nothing out of range -/

@[inline] def setIfInBounds (a : FlatArray α) (i : Nat) (x : α) : FlatArray α := a.set! i x
@[inline] def swapIfInBounds (a : FlatArray α) (i j : Nat) : FlatArray α := if h : i < a.size ∧ j < a.size then a.swap i j h.1 h.2 else a

@[simp, grind =] theorem toArray_setIfInBounds {a : FlatArray α} {i : Nat} {x : α} : (a.setIfInBounds i x).toArray = a.toArray.setIfInBounds i x := toArray_set!
@[simp, grind =] theorem toArray_swapIfInBounds {a : FlatArray α} {i j : Nat} : (a.swapIfInBounds i j).toArray = a.toArray.swapIfInBounds i j := by
  unfold swapIfInBounds Array.swapIfInBounds
  by_cases hi : i < a.size <;> by_cases hj : j < a.size <;> simp [hi, hj]

/-! ## Two arrays, and arrays of arrays -/

/-- As long as the shorter of the two. -/
@[inline] def zipWith (f : α → β → γ) (a : @& FlatArray α) (b : @& FlatArray β) : FlatArray γ :=
  ofFn fun i : Fin (min a.size b.size) => f (a[i.1]'(Nat.lt_of_lt_of_le i.2 (Nat.min_le_left ..))) (b[i.1]'(Nat.lt_of_lt_of_le i.2 (Nat.min_le_right ..)))
@[inline] def zip (a : @& FlatArray α) (b : @& FlatArray β) : FlatArray (α × β) := zipWith Prod.mk a b
@[inline] def flatMap (f : α → FlatArray β) (a : @& FlatArray α) : FlatArray β := a.foldl (fun b x => b ++ f x) ∅

@[simp, grind =] theorem toArray_zipWith {f : α → β → γ} {a : FlatArray α} {b : FlatArray β} : (zipWith f a b).toArray = Array.zipWith f a.toArray b.toArray := by
  rw [zipWith, toArray_ofFn]; apply Array.ext <;> simp
@[simp, grind =] theorem toArray_zip {a : FlatArray α} {b : FlatArray β} : (a.zip b).toArray = a.toArray.zip b.toArray := by
  rw [zip, toArray_zipWith, Array.zip_eq_zipWith]
@[simp, grind =] theorem toArray_flatMap {f : α → FlatArray β} {a : FlatArray α} : (a.flatMap f).toArray = a.toArray.flatMap fun x => (f x).toArray := by
  rw [flatMap, foldl_eq, toArray_foldl (h := fun b x => b ++ (f x).toArray) (fun _ _ => toArray_append), Array.flatMap_eq_foldl]; simp

/-! ## Searches and counts -/

@[inline] def findSome? {β : Type} (f : α → Option β) (a : @& FlatArray α) : Option β :=
  Id.run (forIn a none fun x _ => pure (match f x with | some y => .done (some y) | none => .yield none))
@[specialize] def findIdxFrom (p : α → Bool) (a : @& FlatArray α) (i : Nat) : Option Nat :=
  if h : i < a.size then if p a[i] then some i else findIdxFrom p a (i + 1) else none
@[inline] def findIdx? (p : α → Bool) (a : @& FlatArray α) : Option Nat := a.findIdxFrom p 0
@[inline] def idxOf? [BEq α] (a : @& FlatArray α) (x : α) : Option Nat := a.findIdx? (· == x)
@[inline] def countP (p : α → Bool) (a : @& FlatArray α) : Nat := a.foldl (fun n x => if p x then n + 1 else n) 0
@[inline] def count [BEq α] (x : α) (a : @& FlatArray α) : Nat := a.countP (· == x)
@[inline] def sum [Add α] [Zero α] (a : @& FlatArray α) : α := a.foldr (· + ·) 0

@[simp, grind =] theorem findSome?_eq {β : Type} {f : α → Option β} {a : FlatArray α} : a.findSome? f = a.toArray.findSome? f := by
  rw [findSome?, forIn_eq_forIn_toArray, ← Array.forIn_toList, ← Array.findSome?_toList]
  induction a.toArray.toList with
  | nil => rfl
  | cons x xs ih => rw [List.forIn_cons, List.findSome?_cons]; cases h : f x <;> simp_all

theorem findIdxFrom_eq {p : α → Bool} {a : FlatArray α} {i : Nat} : a.findIdxFrom p i = ((a.toArray.toList.drop i).findIdx? p).map (· + i) := by
  fun_induction findIdxFrom p a i with
  | case1 i h hp => rw [List.drop_eq_getElem_cons (by simpa using h), List.findIdx?_cons]; simp [hp]
  | case2 i h hp ih =>
    rw [ih, List.drop_eq_getElem_cons (i := i) (by simpa using h), List.findIdx?_cons]
    simp only [Array.getElem_toList, getElem_toArray, hp]; simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
  | case3 i h => rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl

@[simp, grind =] theorem findIdx?_eq {p : α → Bool} {a : FlatArray α} : a.findIdx? p = a.toArray.findIdx? p := by
  rw [findIdx?, findIdxFrom_eq]; cases a.toArray; simp
@[simp, grind =] theorem idxOf?_eq [BEq α] {a : FlatArray α} {x : α} : a.idxOf? x = a.toArray.idxOf? x := by
  rw [idxOf?, findIdx?_eq]; cases a.toArray; simp [List.idxOf?]
@[simp, grind =] theorem countP_eq {p : α → Bool} {a : FlatArray α} : a.countP p = a.toArray.countP p := by
  rw [countP, foldl_eq, ← Array.foldl_toList, ← Array.countP_toList]
  suffices ∀ (l : List α) n, l.foldl (fun n x => if p x then n + 1 else n) n = n + l.countP p by simpa using this a.toArray.toList 0
  intro l
  induction l with
  | nil => simp
  | cons x l ih => intro n; rw [List.foldl_cons, ih, List.countP_cons]; split <;> omega
@[simp, grind =] theorem count_eq [BEq α] {x : α} {a : FlatArray α} : a.count x = a.toArray.count x := countP_eq
@[simp, grind =] theorem sum_eq [Add α] [Zero α] {a : FlatArray α} : a.sum = a.toArray.sum := foldr_eq

/-! ## In a monad -/

@[inline] def anyM [Monad m] (p : α → m Bool) (a : @& FlatArray α) : m Bool := forIn a false fun x _ => (fun b => if b then .done true else .yield false) <$> p x
@[inline] def allM [Monad m] (p : α → m Bool) (a : @& FlatArray α) : m Bool := not <$> a.anyM fun x => not <$> p x
@[inline] def filterM [Monad m] (p : α → m Bool) (a : @& FlatArray α) : m (FlatArray α) := a.foldlM (fun b x => (fun c => if c then b.push x else b) <$> p x) ∅
@[inline] def mapIdxM [Monad m] (f : Nat → α → m β) (a : @& FlatArray α) : m (FlatArray β) := a.foldlM (fun b x => b.push <$> f b.size x) (emptyWithCapacity a.size)

/-! ## `for h : x in a` -/

theorem uget_mem {a : FlatArray α} {i : USize} {h hf} : a.uget i h hf ∈ a := by
  rw [mem_def, uget_eq, ← getElem_eq h, ← getElem_toArray (h := by simpa using h)]; exact Array.getElem_mem _

/-- `forInU`, where the body knows that the element is one of `a`. -/
@[specialize] def forInMem {β : Type} [Monad m] (a : @& FlatArray α) (f : (x : α) → x ∈ a → β → m (ForInStep β))
    (hf : a.bytes.size < USize.size) (n : USize) (hn : n.toNat = a.size) (i : USize) (b : β) : m β :=
  if h : i < n then do
    match ← f (a.uget i (hn ▸ USize.lt_iff_toNat_lt.mp h) hf) uget_mem b with
    | .done b => pure b
    | .yield b => forInMem a f hf n hn (i + 1) b
  else pure b
termination_by n.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h
  rw [succ_toNat h]; omega

@[inline] instance [Monad m] : ForIn' m (FlatArray α) α inferInstance where
  forIn' a b f := if hf : Fits a.bytes then forInMem a f hf.lt (countU a.wf) (by rw [countU_toNat _ hf.lt, size_eq]) 0 b else ForIn'.forIn' a.toArray b f

theorem forIn'_eq_forIn'_toArray {β : Type} [Monad m] {a : FlatArray α} {b : β} {f : (x : α) → x ∈ a → β → m (ForInStep β)} :
    ForIn'.forIn' a b f = ForIn'.forIn' a.toArray b f := by
  have go : ∀ hf n hn (i : USize) (b : β),
      a.forInMem f hf n hn i b = ForIn'.forIn' (a.toArray.toList.drop i.toNat) b fun x h b => f x (Array.mem_toList_iff.mp (List.mem_of_mem_drop h)) b := by
    intro hf n hn i b
    fun_induction forInMem a f hf n hn i b with
    | case1 i b h ih =>
      have hi : i.toNat < a.toArray.toList.length := by simpa [← hn] using USize.lt_iff_toNat_lt.mp h
      have e : a.uget i (hn ▸ USize.lt_iff_toNat_lt.mp h) hf = a.toArray.toList[i.toNat] := by simp [uget_eq, getElem_eq]
      simp only [List.drop_eq_getElem_cons hi, List.forIn'_cons, ← e]
      congr 1; funext r
      cases r with
      | done b => rfl
      | yield b => simp only [ih, succ_toNat h]
    | case2 i b h =>
      have : a.toArray.toList.length ≤ i.toNat := by simpa [← hn, USize.lt_iff_toNat_lt] using h
      simp only [List.drop_eq_nil_of_le this, List.forIn'_nil]
  show (if hf : Fits a.bytes then _ else _) = _
  split
  · rw [go]; simp; rfl
  · rfl

/-! ## Sizes and elements

`toArray` turns every question into one about an ordinary array. For a proof that speaks of `a[i]` and `a.size` only, here are the answers without it. -/

section
variable {a b : FlatArray α} {i j n : Nat} {x : α} {f : α → α}

@[simp, grind =] theorem size_set! : (a.set! i x).size = a.size := by rw [← size_toArray]; simp
@[simp, grind =] theorem size_setIfInBounds : (a.setIfInBounds i x).size = a.size := size_set!
@[simp, grind =] theorem size_modify : (a.modify i f).size = a.size := by rw [← size_toArray]; simp
@[simp, grind =] theorem size_pop : a.pop.size = a.size - 1 := by rw [← size_toArray]; simp
@[simp, grind =] theorem size_map {f : α → β} : (a.map f).size = a.size := by rw [← size_toArray]; simp
@[simp, grind =] theorem size_mapIdx {f : Nat → α → β} : (a.mapIdx f).size = a.size := by rw [← size_toArray]; simp
@[simp, grind =] theorem size_ofFn {f : Fin n → α} : (ofFn f).size = n := by rw [← size_toArray]; simp
@[simp, grind =] theorem size_append : (a ++ b).size = a.size + b.size := by rw [← size_toArray]; simp
@[simp, grind =] theorem size_extract {start stop : Nat} : (a.extract start stop).size = min stop a.size - start := by rw [← size_toArray]; simp

/-- An element as one of an ordinary array -/
private theorem at_eq (h : i < a.size) : a[i] = a.toArray[i]'(by simpa using h) := (getElem_toArray _).symm

theorem getElem_push_lt (h : i < a.size) : (a.push x)[i]'(by simp; omega) = a[i] := by simp [getElem_push, h]
@[simp] theorem getElem_push_eq : (a.push x)[a.size]'(by simp) = x := by simp [getElem_push]
@[simp] theorem getElem_set_self {h : i < a.size} : (a.set i x h)[i]'(by simpa using h) = x := by simp [getElem_set]
@[simp] theorem getElem_set_ne {h : i < a.size} (h' : j < a.size) (e : i ≠ j) : (a.set i x h)[j]'(by simpa using h') = a[j] := by simp [getElem_set, e]
@[grind =] theorem getElem_set! (h : j < (a.set! i x).size) : (a.set! i x)[j] = if i = j then x else a[j]'(by simpa using h) := by
  have h' : j < a.toArray.size := by simpa using h
  rw [at_eq h]; simp [Array.getElem_setIfInBounds h']
@[grind =] theorem getElem_modify (h : j < (a.modify i f).size) : (a.modify i f)[j] = if i = j then f (a[j]'(by simpa using h)) else a[j]'(by simpa using h) := by
  rw [at_eq h]; simp [Array.getElem_modify]
@[simp, grind =] theorem getElem_pop (h : i < a.pop.size) : a.pop[i] = a[i]'(by simp at h; omega) := by
  rw [at_eq h]; simp
@[simp, grind =] theorem getElem_replicate (h : i < (replicate n x).size) : (replicate n x)[i] = x := by
  rw [at_eq h]; simp
@[simp, grind =] theorem getElem_map {f : α → β} (h : i < (a.map f).size) : (a.map f)[i] = f (a[i]'(by simpa using h)) := by
  rw [at_eq h]; simp
@[simp, grind =] theorem getElem_mapIdx {f : Nat → α → β} (h : i < (a.mapIdx f).size) : (a.mapIdx f)[i] = f i (a[i]'(by simpa using h)) := by
  rw [at_eq h]; simp
@[simp, grind =] theorem getElem_ofFn {f : Fin n → α} (h : i < (ofFn f).size) : (ofFn f)[i] = f ⟨i, by simpa using h⟩ := by
  rw [at_eq h]; simp

@[grind =] theorem getElem?_push : (a.push x)[i]? = if i = a.size then some x else a[i]? := by simp only [← getElem?_toArray]; simp [Array.getElem?_push]
@[grind =] theorem getElem?_set! : (a.set! i x)[j]? = if i = j then if i < a.size then some x else none else a[j]? := by
  simp only [← getElem?_toArray]; simp [Array.getElem?_setIfInBounds]

variable [Inhabited α]

@[grind =] theorem getElem!_push : (a.push x)[i]! = if i = a.size then x else a[i]! := by
  rw [getElem!_def, getElem?_push, getElem!_def]; by_cases e : i = a.size <;> simp [e]
@[grind =] theorem getElem!_set! : (a.set! i x)[j]! = if i = j ∧ i < a.size then x else a[j]! := by
  rw [getElem!_def, getElem?_set!, getElem!_def]
  by_cases e : i = j
  · subst e; by_cases h : i < a.size <;> simp [h]
  · simp [e]
@[simp] theorem getElem!_set!_self (h : i < a.size) : (a.set! i x)[i]! = x := by rw [getElem!_set!, ite_eq_left ⟨rfl, h⟩]
@[simp] theorem getElem!_set!_ne (e : i ≠ j) : (a.set! i x)[j]! = a[j]! := by rw [getElem!_set!, ite_eq_right fun h => e h.1]
@[grind =] theorem getElem!_replicate : (replicate n x)[i]! = if i < n then x else default := by
  rw [getElem!_def, ← getElem?_toArray, toArray_replicate, Array.getElem?_replicate]; by_cases e : i < n <;> simp [e]
end

end FlatArray
