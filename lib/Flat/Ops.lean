module

public import Flat.Blocks

@[expose] public section

/-! # The other operations of `Array`

Each does on `FlatArray` what the function of the same name does on `Array`, and `toArray_map` and its like say so. A result that is an array
is made with room for all its elements, and `pop`, `modify` and `swap` edit in place. -/

namespace FlatArray

open Flat Buf

variable {α β : Type} [Flat α] [Flat β] {m : Type → Type}

/-! ## Folds -/

@[inline] def foldlM [Monad m] (f : β → α → m β) (b : β) (a : @& FlatArray α) : m β := forIn a b fun x b => .yield <$> f b x
@[inline] def foldl {β : Type} (f : β → α → β) (b : β) (a : @& FlatArray α) : β := Id.run (forIn a b fun x b => pure (.yield (f b x)))
@[inline] def forM [Monad m] (f : α → m PUnit) (a : @& FlatArray α) : m PUnit := forIn a ⟨⟩ fun x b => (fun _ => .yield b) <$> f x

@[inline] instance [Monad m] : ForM m (FlatArray α) α := ⟨fun a f => a.forM f⟩

@[simp, grind =] theorem foldl_eq {β : Type} {f : β → α → β} {b : β} {a : FlatArray α} : a.foldl f b = a.toArray.foldl f b := by
  simp [foldl, forIn_eq_forIn_toArray]

/-- The last element first. -/
@[specialize] def foldrU {β : Type} (f : α → β → β) (a : @& FlatArray α) (i : Nat) (h : i ≤ a.size) (b : β) : β :=
  match i with
  | 0 => b
  | i + 1 => foldrU f a i (Nat.le_of_succ_le h) (f a[i] b)

@[inline] def foldr {β : Type} (f : α → β → β) (b : β) (a : @& FlatArray α) : β := foldrU f a a.size (Nat.le_refl _) b

theorem foldrU_eq {β : Type} {f : α → β → β} {a : FlatArray α} {i : Nat} {h : i ≤ a.size} {b : β} :
    a.foldrU f i h b = (a.toArray.toList.take i).foldr f b := by
  induction i generalizing b with
  | zero => simp [foldrU]
  | succ i ih => rw [foldrU, ih, List.take_add_one, List.foldr_append]; simp [show i < a.size from h]

@[simp, grind =] theorem foldr_eq {β : Type} {f : α → β → β} {b : β} {a : FlatArray α} : a.foldr f b = a.toArray.foldr f b := by
  rw [foldr, foldrU_eq, List.take_of_length_le (by simp), Array.foldr_toList]

/-- A fold that builds a flat array is the same fold on arrays. -/
theorem toArray_foldl {γ : Type} {g : FlatArray β → γ → FlatArray β} {h : Array β → γ → Array β} (e : ∀ b x, (g b x).toArray = h b.toArray x)
    {xs : Array γ} {b : FlatArray β} : (xs.foldl g b).toArray = xs.foldl h b.toArray :=
  (Array.foldl_hom toArray fun b x => (e b x).symm).symm

theorem push_ind {γ : Type} {P : Array γ → Prop} (empty : P #[]) (push : ∀ xs x, P xs → P (xs.push x)) (xs : Array γ) : P xs := by
  generalize h : xs.size = n
  induction n generalizing xs with
  | zero => rw [Array.eq_empty_of_size_eq_zero h]; exact empty
  | succ n ih =>
    obtain ⟨ys, y, rfl⟩ := Array.exists_push_of_size_eq_add_one h
    exact push ys y (ih ys (by simpa using h))

/-! ## Making an array -/

@[inline] def ofArray (xs : @& Array α) : FlatArray α := xs.foldl push (emptyWithCapacity xs.size)
@[inline] def ofList (xs : List α) : FlatArray α := xs.foldl push (emptyWithCapacity xs.length)
@[inline] def singleton (x : α) : FlatArray α := ofList [x]
@[inline] def ofFn {n : Nat} (f : Fin n → α) : FlatArray α := Nat.fold n (fun i h a => a.push (f ⟨i, h⟩)) (emptyWithCapacity n)
@[inline] def toList (a : @& FlatArray α) : List α := a.foldr (· :: ·) []

/-- `#f[x, y, z]` is the flat array of these elements. -/
syntax "#f[" withoutPosition(sepBy(term, ", ", ", ", allowTrailingSep)) "]" : term
macro_rules | `(#f[$xs,*]) => `(FlatArray.ofList [$xs,*])

theorem push_hom (b : FlatArray α) (x : α) : (b.push x).toArray = b.toArray.push x := toArray_push

@[simp, grind =] theorem toArray_ofArray {xs : Array α} : (ofArray xs).toArray = xs := by
  rw [ofArray, toArray_foldl push_hom]; simpa using Array.foldl_push_eq_append (f := id) (as := xs) (bs := #[]) rfl

@[simp, grind =] theorem toArray_ofList {xs : List α} : (ofList xs).toArray = xs.toArray := by
  have := toArray_foldl push_hom (xs := xs.toArray) (b := emptyWithCapacity xs.length)
  rw [ofList, ← List.foldl_toArray, this]; simp

@[simp, grind =] theorem toArray_singleton {x : α} : (singleton x).toArray = #[x] := toArray_ofList

@[simp, grind =] theorem toArray_ofFn {n : Nat} {f : Fin n → α} : (ofFn f).toArray = Array.ofFn f := by
  have : ∀ (k : Nat) (hk : k ≤ n) (a : FlatArray α), (Nat.fold k (fun i h a => a.push (f ⟨i, by omega⟩)) a).toArray =
      a.toArray ++ Array.ofFn fun i : Fin k => f ⟨i, by omega⟩ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro hk a; rw [Nat.fold_succ, toArray_push, ih (by omega), Array.ofFn_succ, Array.append_push]; rfl
  rw [ofFn, this n (Nat.le_refl _)]; simp

@[simp, grind =] theorem toList_eq {a : FlatArray α} : a.toList = a.toArray.toList := by simp [toList]

/-! ## One array from another -/

@[inline] def map (f : α → β) (a : @& FlatArray α) : FlatArray β := a.foldl (fun b x => b.push (f x)) (emptyWithCapacity a.size)
@[inline] def mapIdx (f : Nat → α → β) (a : @& FlatArray α) : FlatArray β := a.foldl (fun b x => b.push (f b.size x)) (emptyWithCapacity a.size)
@[inline] def mapM [Monad m] (f : α → m β) (a : @& FlatArray α) : m (FlatArray β) := a.foldlM (fun b x => b.push <$> f x) (emptyWithCapacity a.size)
@[inline] def filter (p : α → Bool) (a : @& FlatArray α) : FlatArray α := a.foldl (fun b x => if p x then b.push x else b) ∅
@[inline] def filterMap (f : α → Option β) (a : @& FlatArray α) : FlatArray β := a.foldl (fun b x => match f x with | some y => b.push y | none => b) ∅

/-- `a` has room for `b` after its elements. -/
@[inline] def Room (a b : @& FlatArray α) : Prop := Fits a.bytes ∧ a.size + b.size ≤ cap α a.bytes

@[inline] instance (a b : @& FlatArray α) : Decidable (Room a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- `b` after `a`, as one block if `a` has room for it. -/
@[specialize] def blit (a : FlatArray α) (b : @& FlatArray α) : FlatArray α :=
  if h : Room a b then ⟨a.blitBytes b, (blit_ok h.1.lt h.2).1⟩ else b.foldl push a

/-- `a` is edited in place if it has room, and else moves to a block with room for twice as much. -/
@[specialize] def append (a : FlatArray α) (b : @& FlatArray α) : FlatArray α :=
  if Room a b then a.blit b else ((emptyWithCapacity (2 * a.size + b.size)).blit a).blit b

@[inline] def appendArray (a : FlatArray α) (b : @& Array α) : FlatArray α := b.foldl push a
@[inline] def reverse (a : @& FlatArray α) : FlatArray α := a.foldr (fun x b => b.push x) (emptyWithCapacity a.size)

@[inline] instance : Append (FlatArray α) := ⟨append⟩

/-- The elements from `start` up to and without `stop`. -/
@[specialize] def extract (a : @& FlatArray α) (start : Nat := 0) (stop : Nat := a.size) : FlatArray α :=
  let n := min stop a.size - start
  if h : Fits a.bytes ∧ 0 < n then ⟨a.sliceBytes start n, (slice_ok h.1.lt (by omega)).1⟩
  else ofFn fun i : Fin n => a[start + i.1]'(by have := i.2; omega)

@[simp, grind =] theorem toArray_map {f : α → β} {a : FlatArray α} : (a.map f).toArray = a.toArray.map f := by
  rw [map, foldl_eq, toArray_foldl (h := fun b x => b.push (f x)) (fun _ _ => toArray_push)]; simp

@[simp, grind =] theorem toArray_mapIdx {f : Nat → α → β} {a : FlatArray α} : (a.mapIdx f).toArray = a.toArray.mapIdx f := by
  rw [mapIdx, foldl_eq, toArray_foldl (h := fun b x => b.push (f b.size x)) (fun _ _ => by simp), toArray_emptyWithCapacity]
  generalize a.toArray = xs
  induction xs using push_ind with
  | empty => simp
  | push xs x ih => rw [Array.foldl_push, ih, Array.mapIdx_push, Array.size_mapIdx]

theorem toArray_mapM [Monad m] [LawfulMonad m] {f : α → m β} {a : FlatArray α} : toArray <$> a.mapM f = a.toArray.mapM f := by
  have : ∀ (xs : List α) (b : FlatArray β), toArray <$> (forIn xs b fun x b => .yield <$> (b.push <$> f x) : m (FlatArray β)) =
      xs.foldlM (fun b x => b.push <$> f x) b.toArray := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro b
      rw [List.forIn_cons, List.foldlM_cons, map_bind]
      simp only [bind_map_left, ih, toArray_push]
  rw [mapM, foldlM, forIn_eq_forIn_toArray, Array.mapM_eq_foldlM_push, ← Array.forIn_toList, this]; simp

@[simp, grind =] theorem toArray_filter {p : α → Bool} {a : FlatArray α} : (a.filter p).toArray = a.toArray.filter p := by
  rw [filter, foldl_eq, toArray_foldl (h := fun b x => if p x then b.push x else b) (fun _ _ => by split <;> simp)]; simp [Array.filter]

@[simp, grind =] theorem toArray_filterMap {f : α → Option β} {a : FlatArray α} : (a.filterMap f).toArray = a.toArray.filterMap f := by
  rw [filterMap, foldl_eq, toArray_foldl (h := fun b x => match f x with | some y => b.push y | none => b) (fun _ x => by cases f x <;> simp),
    toArray_empty]
  generalize a.toArray = xs
  induction xs using push_ind with
  | empty => simp
  | push xs x ih => rw [Array.foldl_push, ih]; rw [Array.filterMap_push (xs := xs) (a := x) (by simp)]; cases f x <;> rfl

theorem toArray_blit {a b : FlatArray α} : (a.blit b).toArray = a.toArray ++ b.toArray := by
  unfold blit
  split
  · rename_i h
    obtain ⟨_, h2, h3, h4⟩ := blit_ok h.1.lt h.2
    refine toArray_eq (h2.trans (by simp)) fun i hi => ?_
    rw [Array.size_append, size_toArray, size_toArray] at hi
    rw [Array.getElem_append]
    split
    · rename_i hi'
      rw [size_toArray] at hi'
      exact (h3 i hi').trans (item_eq hi')
    · rename_i hi'
      rw [size_toArray] at hi'
      have hj : i - a.toArray.size < b.size := by rw [size_toArray]; omega
      have e : a.size + (i - a.toArray.size) = i := by rw [size_toArray]; omega
      have h5 := h4 _ hj
      rw [e] at h5
      exact h5.trans (item_eq hj)
  · rw [foldl_eq, toArray_foldl push_hom]; simpa using Array.foldl_push_eq_append (f := id) (as := b.toArray) (bs := a.toArray) rfl

@[simp, grind =] theorem toArray_append {a b : FlatArray α} : (a ++ b).toArray = a.toArray ++ b.toArray := by
  show (append a b).toArray = _
  unfold append
  split
  · exact toArray_blit
  · rw [toArray_blit, toArray_blit]; simp

@[simp, grind =] theorem toArray_appendArray {a : FlatArray α} {b : Array α} : (a.appendArray b).toArray = a.toArray ++ b := by
  rw [appendArray, toArray_foldl push_hom]; simpa using Array.foldl_push_eq_append (f := id) (as := b) (bs := a.toArray) rfl

@[simp, grind =] theorem toArray_reverse {a : FlatArray α} : a.reverse.toArray = a.toArray.reverse := by
  rw [reverse, foldr_eq, ← Array.foldr_hom toArray (g₂ := fun x b => b.push x) fun _ _ => toArray_push.symm]; simp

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

@[inline] def any (a : @& FlatArray α) (p : α → Bool) : Bool := Id.run (forIn a false fun x _ => pure (if p x then .done true else .yield false))
@[inline] def all (a : @& FlatArray α) (p : α → Bool) : Bool := !a.any fun x => !p x
@[inline] def contains [BEq α] (a : @& FlatArray α) (x : α) : Bool := a.any (x == ·)
@[inline] def find? (p : α → Bool) (a : @& FlatArray α) : Option α := Id.run (forIn a none fun x _ => pure (if p x then .done (some x) else .yield none))
@[inline] def getD (a : @& FlatArray α) (i : Nat) (x : α) : α := if h : i < a.size then a[i] else x
@[inline] def back? (a : @& FlatArray α) : Option α := a[a.size - 1]?
@[inline] def back! [Inhabited α] (a : @& FlatArray α) : α := a[a.size - 1]!

@[specialize] def eqFrom (p : α → α → Bool) (a b : @& FlatArray α) (h : a.size = b.size) (i : Nat) (hi : i ≤ a.size) : Bool :=
  match i with
  | 0 => true
  | i + 1 => p a[i] b[i] && eqFrom p a b h i (Nat.le_of_succ_le hi)

@[inline] instance [BEq α] : BEq (FlatArray α) := ⟨fun a b => if h : a.size = b.size then eqFrom (· == ·) a b h a.size (Nat.le_refl _) else false⟩

@[simp, grind =] theorem any_eq {a : FlatArray α} {p : α → Bool} : a.any p = a.toArray.any p := by
  rw [any, forIn_eq_forIn_toArray, ← Array.forIn_toList, ← Array.any_toList]
  induction a.toArray.toList with
  | nil => rfl
  | cons x xs ih => rw [List.forIn_cons, List.any_cons]; cases h : p x <;> simp_all

@[simp, grind =] theorem all_eq {a : FlatArray α} {p : α → Bool} : a.all p = a.toArray.all p := by rw [all, any_eq, Array.all_eq_not_any_not]

@[simp, grind =] theorem contains_eq [BEq α] {a : FlatArray α} {x : α} : a.contains x = a.toArray.contains x := by
  rw [contains, any_eq]; rfl

@[simp, grind =] theorem find?_eq {a : FlatArray α} {p : α → Bool} : a.find? p = a.toArray.find? p := by
  rw [find?, forIn_eq_forIn_toArray, ← Array.forIn_toList, ← Array.find?_toList]
  induction a.toArray.toList with
  | nil => rfl
  | cons x xs ih => rw [List.forIn_cons, List.find?_cons]; cases h : p x <;> simp_all

@[simp, grind =] theorem getElem?_toArray {a : FlatArray α} {i : Nat} : a.toArray[i]? = a[i]? := by
  by_cases h : i < a.size
  · rw [getElem?_pos a.toArray i (by simpa using h), getElem?_pos a i h, getElem_toArray]
  · rw [getElem?_neg a.toArray i (by simpa using h), getElem?_neg a i h]

@[simp, grind =] theorem getD_eq {a : FlatArray α} {i : Nat} {x : α} : a.getD i x = a.toArray.getD i x := by simp [getD, Array.getD]
@[simp, grind =] theorem back?_eq {a : FlatArray α} : a.back? = a.toArray.back? := by simp [back?, Array.back?]
@[simp, grind =] theorem back!_eq [Inhabited α] {a : FlatArray α} : a.back! = a.toArray.back! := by simp [back!, Array.back!]

theorem eqFrom_iff {p : α → α → Bool} {a b : FlatArray α} {h : a.size = b.size} {i : Nat} {hi : i ≤ a.size} :
    eqFrom p a b h i hi = true ↔ ∀ j (hj : j < i), p a[j] b[j] = true := by
  induction i with
  | zero => simp [eqFrom]
  | succ i ih =>
    rw [eqFrom, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h1, h2⟩ j hj => if e : j = i then by subst e; exact h1 else h2 j (by omega), fun h => ⟨h i (by omega), fun j hj => h j (by omega)⟩⟩

@[simp, grind =] theorem beq_eq [BEq α] {a b : FlatArray α} : (a == b) = (a.toArray == b.toArray) := by
  show (if h : a.size = b.size then _ else _) = _
  rw [Array.beq_eq_decide, Bool.eq_iff_iff]
  by_cases h : a.size = b.size <;> simp [h, eqFrom_iff]

/-! ## Edits in place -/

@[inline] def modify (a : FlatArray α) (i : Nat) (f : α → α) : FlatArray α := if h : i < a.size then let x := a[i]; a.set i (f x) h else a
@[inline] def swap (a : FlatArray α) (i j : Nat) (hi : i < a.size := by get_elem_tactic) (hj : j < a.size := by get_elem_tactic) : FlatArray α :=
  let x := a[i]
  let y := a[j]
  (a.set i y hi).set j x (by simpa using hj)

@[simp, grind =] theorem toArray_modify {a : FlatArray α} {i : Nat} {f : α → α} : (a.modify i f).toArray = a.toArray.modify i f := by
  unfold modify
  apply Array.ext
  · split <;> simp
  · intro j h1 h2
    by_cases h : i < a.size
    · simp only [dite_eq_left h, toArray_set, Array.getElem_modify, Array.getElem_set]
      split
      · rename_i e; subst e; simp
      · rfl
    · simp only [dite_eq_right h, Array.getElem_modify]
      rw [ite_eq_right (by have : j < a.size := by simpa using h2
                           omega)]

@[simp, grind =] theorem toArray_swap {a : FlatArray α} {i j : Nat} {hi hj} :
    (a.swap i j hi hj).toArray = a.toArray.swap i j (by simpa using hi) (by simpa using hj) := by
  simp [swap, Array.swap_def]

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

instance [Repr α] : Repr (FlatArray α) := ⟨fun a _ => "#f" ++ (repr a.toArray).pretty.drop 1⟩

end FlatArray
