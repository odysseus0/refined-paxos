module

public meta import Lean
public import Flat.Set
public import Flat.Ops
public import Flat.Mirror
public import Std.Data.HashSet

@[expose] public section

/-! # Loops over a set, and the other operations of `Std.HashSet` -/

open Flat Flat.Probe

namespace Flat.Table

variable {α ε : Type} [Flat α] [Load ε]

/-- The element whose words are all zero. -/
@[inline] def null (α : Type) [Flat α] : α := ofWords fun _ _ => 0

/-- The elements in the slots from `i` on, each with its slot. -/
def items (α ε : Type) [Flat α] [Load ε] (b : ByteArray) (i : Nat) : List (α × Nat) :=
  ((List.range' i (cap α ε b - i)).filter fun j => (slot α ε b j).isSome).map fun j => (readAt α b (slotOff α ε j), j)

/-- All elements. The one that has no slot comes first and counts as slot `cap`. -/
def all (α ε : Type) [Flat α] [Load ε] (b : ByteArray) : List (α × Nat) := (if W b 1 ≠ 0 then [(null α, cap α ε b)] else []) ++ items α ε b 0

theorem items_of_lt {b : ByteArray} {i : Nat} (hi : i < cap α ε b) :
    items α ε b i = if (slot α ε b i).isSome then (readAt α b (slotOff α ε i), i) :: items α ε b (i + 1) else items α ε b (i + 1) := by
  unfold items
  rw [show cap α ε b - i = (cap α ε b - (i + 1)) + 1 by omega, List.range'_succ, List.filter_cons]
  split <;> simp

theorem items_of_le {b : ByteArray} {i : Nat} (hi : cap α ε b ≤ i) : items α ε b i = [] := by simp [items, Nat.sub_eq_zero_of_le hi]

/-- Visit the occupied slots from `i` on. -/
@[specialize] def forSlotsU {m : Type → Type} [Monad m] {β : Type} (b : @& ByteArray) (hs : Shape α ε b) (hf : b.size < USize.size)
    (g : α → (i : USize) → i.toNat < cap α ε b → β → m (ForInStep β)) (n : USize) (hn : n.toNat = cap α ε b) (i : USize) (acc : β) : m β :=
  if hi : i < n then
    have hi : i.toNat < cap α ε b := hn ▸ USize.lt_iff_toNat_lt.mp hi
    have hr : 8 * ((offU α ε i).toNat + words α) ≤ b.size := by rw [offU_toNat hs hf hi]; exact hs.slot_le hi
    if eqU α (fun _ _ => 0) b (offU α ε i) hf hr then forSlotsU b hs hf g n hn (i + 1) acc
    else do
      match ← g (readU α b (offU α ε i) hf hr) i hi acc with
      | .done acc => pure acc
      | .yield acc => forSlotsU b hs hf g n hn (i + 1) acc
  else pure acc
termination_by cap α ε b - i.toNat
decreasing_by all_goals (rw [show (i + 1).toNat = i.toNat + 1 by
  rw [USize.toNat_add, toNat_one]; exact Nat.mod_eq_of_lt (show _ < USize.size by have := (hs.lt hf).2.1; omega)]; omega)

theorem forSlotsU_eq {m : Type → Type} [Monad m] {β : Type} {b : ByteArray} {hs : Shape α ε b} {hf : b.size < USize.size}
    {g : α → (i : USize) → i.toNat < cap α ε b → β → m (ForInStep β)} {k : α × Nat → β → m (ForInStep β)} (hk : ∀ x i h, g x i h = k (x, i.toNat))
    {n : USize} {hn : n.toNat = cap α ε b} {i : USize} {acc : β} : forSlotsU b hs hf g n hn i acc = forIn (items α ε b i.toNat) acc k := by
  have succ {i : USize} (hi : i.toNat < cap α ε b) : (i + 1).toNat = i.toNat + 1 := by
    rw [USize.toNat_add, toNat_one]; exact Nat.mod_eq_of_lt (show _ < USize.size by have := (hs.lt hf).2.1; omega)
  fun_induction forSlotsU b hs hf g n hn i acc with
  | case1 i acc _ hi hr h0 ih =>
    rw [eqU_iff, offU_toNat hs hf hi] at h0
    rw [ih, items_of_lt hi, slot_eq_none.mpr h0, succ hi]; rfl
  | case2 i acc _ hi hr h0 ih =>
    rw [items_of_lt hi, ite_eq_left, List.forIn_cons, hk, readU_eq, offU_toNat hs hf hi]
    · congr 1; funext r; cases r with
      | done => rfl
      | yield acc => dsimp only; rw [ih, succ hi]
    · rw [eqU_iff, offU_toNat hs hf hi] at h0
      rw [Option.isSome_iff_ne_none, Ne, slot_eq_none]; exact h0
  | case3 i acc h =>
    rw [items_of_le (by have := mt USize.lt_iff_toNat_lt.mpr h; omega), List.forIn_nil]

/-- Visit all elements. -/
@[inline] def forAll {m : Type → Type} [Monad m] {β : Type} (b : @& ByteArray) (h : WF α ε b) (hf : b.size < USize.size)
    (g : α → (i : USize) → i.toNat ≤ cap α ε b → β → m (ForInStep β)) (acc : β) : m β :=
  have hs := h.toBody.toShape
  have hn := slots_toNat hs hf
  let rest (acc : β) : m β := forSlotsU b hs hf (fun x i h => g x i (Nat.le_of_lt h)) (maskOf α ε b + 1) hn 0 acc
  if getU b 1 hf (by have := hs.size; rw [toNat_one]; omega) != 0 then do
    match ← g (null α) (maskOf α ε b + 1) (Nat.le_of_eq hn) acc with
    | .done acc => pure acc
    | .yield acc => rest acc
  else rest acc

theorem forAll_eq {m : Type → Type} [Monad m] {β : Type} {b : ByteArray} {h : WF α ε b} {hf : b.size < USize.size}
    {g : α → (i : USize) → i.toNat ≤ cap α ε b → β → m (ForInStep β)} {k : α × Nat → β → m (ForInStep β)} (hk : ∀ x i h, g x i h = k (x, i.toNat))
    {acc : β} : forAll b h hf g acc = forIn (all α ε b) acc k := by
  have hs := h.toBody.toShape
  have hn := slots_toNat hs hf
  have hr (acc : β) := forSlotsU_eq (hs := hs) (hf := hf) (g := fun x i h => g x i (Nat.le_of_lt h)) (k := k) (fun x i h => hk x i _) (hn := hn) (i := 0) (acc := acc)
  unfold forAll all
  dsimp only
  simp only [hr, getU_eq, toNat_one, bne_iff_ne]
  split
  · simp only [List.singleton_append, List.forIn_cons, hk, hn]; rfl
  · rfl

theorem toList_toArray {b : ByteArray} (hw : WF α ε b) : (toArray α ε b).toList = (all α ε b).map (·.1) := by
  have go : ∀ n ≤ cap α ε b, ∀ start : Array α, (Nat.fold n (fun i _ out => if (slot α ε b i).isSome then
      out.push (readAt α b (slotOff α ε i)) else out) start).toList =
      start.toList ++ ((List.range' 0 n).filter fun j => (slot α ε b j).isSome).map fun j => readAt α b (slotOff α ε j) := by
    intro n hn start
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.fold_succ, List.range'_1_concat, List.filter_append, List.map_append, ← List.append_assoc, ← ih (by omega)]
      split <;> rename_i h <;> simp [h]
  unfold toArray all items
  dsimp only
  rw [go _ (Nat.le_refl _), List.map_append, List.map_map]
  congr 1
  by_cases h : W b 1 = 0
  · simp [h]
  · obtain ⟨x, hx⟩ := hw.flag h
    have e : (ofWords fun _ _ => 0 : α) = x :=
      (congrArg ofWords (by funext i hi; simpa [zero, enc] using (congrArg (fun v => v[i]) hx).symm)).trans (ofWords_word x)
    simp [h, e, hx, null]

end Flat.Table

namespace Flat

/-- For elements without a hash of their own. No program runs it. -/
@[reducible] def oneHash {α : Type} : Hashable α := ⟨fun _ => 0⟩

set_option hygiene false in
/-- Folds of the set `S` of `α`, from `for`. -/
macro "set_folds " S:term : command => `(
  @[inline] def foldM {m : Type → Type} [Monad m] {β : Type} (f : β → α → m β) (b : β) (s : @& $S) : m β := forIn s b fun x b => .yield <$> f b x
  @[inline] def fold {β : Type} (f : β → α → β) (b : β) (s : @& $S) : β := Id.run (forIn s b fun x b => pure (.yield (f b x)))
  @[inline] def forM {m : Type → Type} [Monad m] (f : α → m PUnit) (s : @& $S) : m PUnit := forIn s ⟨⟩ fun x b => (fun _ => .yield b) <$> f x
  @[inline] def any (s : @& $S) (p : α → Bool) : Bool := Id.run (forIn s false fun x _ => pure (if p x then .done true else .yield false))
  @[inline] def all (s : @& $S) (p : α → Bool) : Bool := !s.any fun x => !p x

  theorem fold_eq_foldl_toList {β : Type} {f : β → α → β} {b : β} {s : $S} : s.fold f b = s.toList.foldl f b := by
    simp [fold, forIn_eq_forIn_toList]
  theorem any_eq_any_toList {s : $S} {p : α → Bool} : s.any p = s.toList.any p := by
    rw [any, forIn_eq_forIn_toList]
    generalize s.toList = l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.forIn_cons, List.any_cons]; cases h : p x <;> simp_all
  theorem all_eq_all_toList {s : $S} {p : α → Bool} : s.all p = s.toList.all p := by rw [all, any_eq_any_toList, List.all_eq_not_any_not])

set_option hygiene false in
/-- The functions of a set that come from its others, for all sets of the library: `S` is a set of `α` with `insert`, `x ∈ s`, `fold` and `toList`. -/
macro "set_operations " S:term : command => `(
  @[inline] def get? (s : @& $S) (x : α) : Option α := if x ∈ s then some x else none
  /-- The element of the set that equals `x`. Here that is `x` itself. -/
  @[inline] def get (s : @& $S) (x : α) (_ : x ∈ s) : α := x
  @[inline] def getD (s : @& $S) (x fallback : α) : α := if x ∈ s then x else fallback
  @[inline] def get! [Inhabited α] (s : @& $S) (x : α) : α := s.getD x default

  @[inline] def insertMany {ρ : Type} [ForIn Id ρ α] (s : $S) (xs : ρ) : $S := Id.run (forIn xs s fun x s => pure (.yield (s.insert x)))
  @[inline] def ofArray (xs : @& Array α) : $S := insertMany ∅ xs
  @[inline] def ofList (xs : List α) : $S := insertMany ∅ xs
  @[inline] def filter (p : α → Bool) (s : @& $S) : $S := s.fold (fun t x => if p x then t.insert x else t) ∅

  @[inline] def partition (p : α → Bool) (s : @& $S) : $S × $S := (s.filter p, s.filter fun x => !p x)
  instance [Repr α] : Repr $S := ⟨fun s n => reprPrec s.toList n⟩
  @[inline] def union (s t : $S) : $S := s.insertMany t
  @[inline] def inter (s t : @& $S) : $S := s.filter fun x => x ∈ t
  @[inline] def diff (s t : @& $S) : $S := s.filter fun x => !t.contains x
  @[inline] instance : Union ($S) := ⟨union⟩
  @[inline] instance : Inter ($S) := ⟨inter⟩
  @[inline] instance : SDiff ($S) := ⟨diff⟩
  @[inline] instance : Insert α ($S) := ⟨fun x s => s.insert x⟩
  @[inline] instance : Singleton α ($S) := ⟨fun x => (∅ : $S).insert x⟩)

set_option hygiene false in
/-- The theorems of `Std.HashSet` for the set `S`, in the same words. A set brings what `x ∈ s` means after each change, and that `toList` has each element once.
A set without `erase` has no law `mem_erase'`, and gets the rest. -/
macro "set_theorems " S:term : command => do
  let some name := S.raw.find? (·.isIdent) | Lean.Macro.throwUnsupported
  let name : Lean.Ident := ⟨name⟩
  let hasErase ← Lean.Macro.hasDecl ((← Lean.Macro.getCurrNamespace) ++ `mem_erase')
  let names := #[`toExt_mem, `toExt_contains, `toExt_size, `toExt_isEmpty, `toExt_get?, `toExt_get, `toExt_getD, `toExt_get!, `toExt_insert, `toExt_containsThenInsert,
    `toExt_emptyWithCapacity, `toExt_empty, `toExt_insertMany, `toExt_ofList, `toExt_filter, `toExt_union, `toExt_inter, `toExt_diff].map Lean.mkIdent
  let names := if hasErase then names.push (Lean.mkIdent `toExt_erase) else names
  let erase ← if !hasErase then `(section end) else `(
    theorem toExt_erase {s : $S} {x : α} : s.toExt.erase x = (s.erase x).toExt := toExt_eq fun y => by rw [Std.ExtHashSet.mem_erase, beq_eq_false_iff_ne, toExt_mem, mem_erase', ne_comm])
  `(
  /-- The same elements in a set of Lean's library. No program runs it. The theorems come from there. -/
  def toExt (s : $S) : Std.ExtHashSet α := .ofList s.toList

  section
  set_option linter.unusedSectionVars false
  variable {s t : $S} {x y : α}

  theorem distinct_toList : s.toList.Pairwise fun a b => (a == b) = false := (List.nodup_iff_pairwise_ne.mp nodup_toList).imp (by simp)
  theorem toExt_mem : x ∈ s.toExt ↔ x ∈ s := by rw [toExt, Std.ExtHashSet.mem_ofList, List.contains_iff_mem, mem_toList]
  theorem toExt_eq {t : Std.ExtHashSet α} (h : ∀ x, x ∈ t ↔ x ∈ s) : t = s.toExt := Std.ExtHashSet.ext_mem fun x => (h x).trans toExt_mem.symm
  theorem toExt_contains : s.toExt.contains x = s.contains x := by rw [Bool.eq_iff_iff, contains_iff_mem]; exact toExt_mem
  theorem toExt_size : s.toExt.size = s.size := (Std.ExtHashSet.size_ofList distinct_toList).trans length_toList
  theorem toExt_isEmpty : s.toExt.isEmpty = s.isEmpty := by
    rw [Bool.eq_iff_iff, Std.ExtHashSet.isEmpty_iff, Std.ExtHashSet.eq_empty_iff_size_eq_zero, toExt_size]; exact beq_iff_eq.symm
  theorem toExt_get? : s.toExt.get? x = s.get? x := by
    rw [get?]; split
    · exact Std.ExtHashSet.get?_eq_some (toExt_mem.mpr ‹_›)
    · exact Std.ExtHashSet.get?_eq_none (mt toExt_mem.mp ‹_›)
  theorem toExt_get {h : x ∈ s.toExt} : s.toExt.get x h = s.get x (toExt_mem.mp h) := Std.ExtHashSet.get_eq h
  theorem toExt_getD : s.toExt.getD x y = s.getD x y := by rw [Std.ExtHashSet.getD_eq_getD_get?, toExt_get?, get?, getD]; split <;> rfl
  theorem toExt_get! [Inhabited α] : s.toExt.get! x = s.get! x := by rw [Std.ExtHashSet.get!_eq_getD_default]; exact toExt_getD
  theorem toExt_insert : s.toExt.insert x = (s.insert x).toExt := toExt_eq fun y => by rw [Std.ExtHashSet.mem_insert, beq_iff_eq, toExt_mem, mem_insert', eq_comm]
  theorem toExt_containsThenInsert : s.toExt.containsThenInsert x = ((s.containsThenInsert x).1, (s.containsThenInsert x).2.toExt) :=
    Prod.ext (Std.ExtHashSet.containsThenInsert_fst.trans (toExt_contains.trans containsThenInsert_fst.symm))
      (Std.ExtHashSet.containsThenInsert_snd.trans (toExt_insert.trans (congrArg toExt containsThenInsert_snd.symm)))
  theorem toExt_emptyWithCapacity {n : Nat} : Std.ExtHashSet.emptyWithCapacity n = (emptyWithCapacity n : $S).toExt := toExt_eq fun _ => by
    simp [Std.ExtHashSet.emptyWithCapacity_eq, not_mem_emptyWithCapacity]
  theorem toExt_empty : (∅ : Std.ExtHashSet α) = (∅ : $S).toExt := toExt_eq fun y =>
    ⟨fun h => absurd h Std.ExtHashSet.not_mem_empty, fun h => absurd h not_mem_emptyWithCapacity⟩
  theorem insertMany_list {l : List α} : s.insertMany l = l.foldl insert s := by simp [insertMany]
  theorem insertMany_array {xs : Array α} : s.insertMany xs = s.insertMany xs.toList := by simp [insertMany]
  theorem toExt_insertMany {l : List α} : s.toExt.insertMany l = (s.insertMany l).toExt := by
    rw [insertMany_list]
    induction l generalizing s with
    | nil => exact Std.ExtHashSet.insertMany_nil
    | cons x l ih => rw [Std.ExtHashSet.insertMany_cons, toExt_insert, ih, List.foldl_cons]
  theorem toExt_ofList {l : List α} : Std.ExtHashSet.ofList l = (ofList l : $S).toExt := by
    rw [Std.ExtHashSet.ofList_eq_insertMany_empty, toExt_empty, toExt_insertMany]; rfl
  theorem toExt_filter {p : α → Bool} : s.toExt.filter p = (s.filter p).toExt := by
    have e : s.filter p = ofList (s.toList.filter p) := by rw [filter, fold_eq_foldl_toList, ofList, insertMany_list, List.foldl_filter]
    rw [e, ← toExt_ofList]
    refine Std.ExtHashSet.ext_mem fun y => ?_
    rw [Std.ExtHashSet.mem_filter, Std.ExtHashSet.mem_ofList, List.contains_iff_mem, List.mem_filter, mem_toList]
    simp [toExt_mem, Std.ExtHashSet.get_eq]
  theorem toExt_union : s.toExt ∪ t.toExt = (s ∪ t).toExt := by
    have e : s ∪ t = s.insertMany t.toList := by show s.insertMany t = _; simp only [insertMany, forIn_eq_forIn_toList]
    rw [e, ← toExt_insertMany]
    refine Std.ExtHashSet.ext_mem fun y => ?_
    rw [Std.ExtHashSet.mem_union_iff, Std.ExtHashSet.mem_insertMany_list, List.contains_iff_mem, mem_toList, toExt_mem (s := t)]
  theorem toExt_inter : s.toExt ∩ t.toExt = (s ∩ t).toExt := .trans (Std.ExtHashSet.ext_mem fun y => by
    rw [Std.ExtHashSet.mem_inter_iff, Std.ExtHashSet.mem_filter]; simp [toExt_mem, Std.ExtHashSet.get_eq]) toExt_filter
  theorem toExt_diff : s.toExt \ t.toExt = (s \ t).toExt := .trans (Std.ExtHashSet.ext_mem fun y => by
    rw [Std.ExtHashSet.mem_diff_iff, Std.ExtHashSet.mem_filter]; simp [toExt_mem, Std.ExtHashSet.get_eq, ← contains_iff_mem]) toExt_filter
  end

  $erase:command
  mirror_theorems $S from Std.ExtHashSet α, Std.HashSet by toExt using [$names,*]

  section
  set_option linter.unusedSectionVars false
  variable {s t : $S} {x y : α}

  @[simp] theorem insert_eq_insert : Insert.insert x s = s.insert x := rfl
  @[simp] theorem singleton_eq_insert : ({x} : $S) = (∅ : $S).insert x := rfl
  attribute [simp] containsThenInsert_snd
  attribute [simp, grind .] not_mem_emptyWithCapacity
  attribute [simp, grind =] length_toList mem_toList

  /-! ## No elements -/

  theorem isEmpty_eq_size_eq_zero : s.isEmpty = (s.size == 0) := rfl
  theorem isEmpty_iff_forall_not_mem : s.isEmpty = true ↔ ∀ x, ¬ x ∈ s := by
    rw [← toExt_isEmpty, Std.ExtHashSet.isEmpty_iff, Std.ExtHashSet.eq_empty_iff_forall_not_mem]; simp only [toExt_mem]
  theorem contains_eq_false_iff_not_mem : s.contains x = false ↔ ¬ x ∈ s := by rw [← Bool.not_eq_true, contains_iff_mem]
  theorem not_mem_of_isEmpty (h : s.isEmpty = true) : ¬ x ∈ s := isEmpty_iff_forall_not_mem.mp h x
  theorem contains_of_isEmpty (h : s.isEmpty = true) : s.contains x = false := contains_eq_false_iff_not_mem.mpr (not_mem_of_isEmpty h)
  theorem contains_emptyWithCapacity {n : Nat} : (emptyWithCapacity n : $S).contains x = false := contains_eq_false_iff_not_mem.mpr not_mem_emptyWithCapacity
  theorem isEmpty_emptyWithCapacity {n : Nat} : (emptyWithCapacity n : $S).isEmpty = true := isEmpty_iff_forall_not_mem.mpr fun _ => not_mem_emptyWithCapacity
  theorem isEmpty_eq_false_iff_exists_mem : s.isEmpty = false ↔ ∃ x, x ∈ s := by rw [← Bool.not_eq_true, isEmpty_iff_forall_not_mem]; simp
  @[simp, grind =] theorem isEmpty_empty : (∅ : $S).isEmpty = true := isEmpty_iff_forall_not_mem.mpr fun _ => not_mem_empty
  @[simp, grind =] theorem size_emptyWithCapacity {n : Nat} : (emptyWithCapacity n : $S).size = 0 := by
    rw [← toExt_size, ← toExt_emptyWithCapacity, Std.ExtHashSet.emptyWithCapacity_eq, Std.ExtHashSet.size_empty]
  @[simp, grind =] theorem isEmpty_insert : (s.insert x).isEmpty = false := isEmpty_eq_false_iff_exists_mem.mpr ⟨x, mem_insert_self (m := s) (k := x)⟩

  /-! ## The elements in order -/

  @[simp, grind =] theorem contains_toList : s.toList.contains x = s.contains x := by rw [Bool.eq_iff_iff, List.contains_iff_mem, mem_toList, contains_iff_mem]

  theorem mem_of_mem_toList (h : x ∈ s.toList) : x ∈ s := mem_toList.mp h
  theorem isEmpty_toList : s.toList.isEmpty = s.isEmpty := by rw [isEmpty_eq_size_eq_zero, ← length_toList]; cases s.toList <;> rfl
  theorem toList_emptyWithCapacity {n : Nat} : (emptyWithCapacity n : $S).toList = [] := List.isEmpty_iff.mp (isEmpty_toList.trans isEmpty_emptyWithCapacity)
  theorem toList_empty : (∅ : $S).toList = [] := List.isEmpty_iff.mp (isEmpty_toList.trans isEmpty_empty)

  variable {p : α → Bool}

  theorem any_eq_true_iff_exists_mem : s.any p = true ↔ ∃ x, x ∈ s ∧ p x = true := by rw [any_eq_any_toList, List.any_eq_true]; simp only [mem_toList]
  theorem any_eq_false_iff_forall_mem : s.any p = false ↔ ∀ x, x ∈ s → p x = false := by rw [← Bool.not_eq_true, any_eq_true_iff_exists_mem]; simp
  theorem all_eq_true_iff_forall_mem : s.all p = true ↔ ∀ x, x ∈ s → p x = true := by rw [all_eq_all_toList, List.all_eq_true]; simp only [mem_toList]
  theorem all_eq_false_iff_exists_mem : s.all p = false ↔ ∃ x, x ∈ s ∧ p x = false := by rw [← Bool.not_eq_true, all_eq_true_iff_forall_mem]; simp

  /-! ## Arrays

  Lean has no theorem for a set from an array. -/

  @[simp, grind =] theorem mem_insertMany_array {xs : Array α} : y ∈ s.insertMany xs ↔ y ∈ s ∨ y ∈ xs := by rw [insertMany_array, mem_insertMany_list]; simp

  @[simp, grind =] theorem mem_ofArray {xs : Array α} : y ∈ (ofArray xs : $S) ↔ y ∈ xs := by rw [ofArray, mem_insertMany_array]; simp

  /-! ## Lists -/

  theorem insertMany_nil : s.insertMany [] = s := by simp [insertMany]
  theorem insertMany_cons {l : List α} : s.insertMany (x :: l) = (s.insert x).insertMany l := by simp [insertMany]
  theorem insertMany_list_singleton : s.insertMany [x] = s.insert x := by simp [insertMany]
  theorem insertMany_append {l₁ l₂ : List α} : s.insertMany (l₁ ++ l₂) = (s.insertMany l₁).insertMany l₂ := by simp [insertMany]
  theorem ofList_nil : ofList ([] : List α) = (∅ : $S) := insertMany_nil
  theorem ofList_singleton : ofList [x] = (∅ : $S).insert x := insertMany_list_singleton
  theorem ofList_cons {l : List α} : ofList (x :: l) = ((∅ : $S).insert x).insertMany l := insertMany_cons
  theorem ofList_eq_insertMany_empty {l : List α} : ofList l = (∅ : $S).insertMany l := rfl
  end

  grind_pattern size_le_size_insertMany_list => (insertMany m l).size
  grind_pattern size_insertMany_list_le => (insertMany m l).size
  grind_pattern size_ofList_le => (ofList l : $S).size
  grind_pattern size_filter_le_size => (m.filter f).size
  attributes_from Std.HashSet for $name)

end Flat

namespace FlatSet

variable {α : Type} [Flat α]

omit [Flat α] in
theorem forIn_map {m : Type → Type} [Monad m] {β γ : Type} {f : γ → α} {k : α → β → m (ForInStep β)} {l : List γ} {b : β} :
    ForIn.forIn (l.map f) b k = ForIn.forIn l b fun x => k (f x) := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.forIn_cons, List.forIn_cons]; congr 1; funext r; cases r with
    | done => rfl
    | yield => exact ih

theorem toList_toArray' {s : FlatSet α} : s.toArray.toList = (Table.all α Table.Alone s.bytes).map (·.1) := Table.toList_toArray s.wf

@[inline] protected def forIn {m : Type → Type} {β : Type} [Monad m] (s : @& FlatSet α) (b : β) (f : α → β → m (ForInStep β)) : m β :=
  if hf : Fits s.bytes then Table.forAll s.bytes s.wf hf.lt (fun x _ _ => f x) b else ForIn.forIn s.toArray b f

@[inline] instance {m : Type → Type} [Monad m] : ForIn m (FlatSet α) α := ⟨fun s b f => s.forIn b f⟩

/-- `for x in s` visits each element once. -/
theorem forIn_eq_forIn_toArray' {m : Type → Type} {β : Type} [Monad m] {s : FlatSet α} {f : α → β → m (ForInStep β)} {b : β} :
    ForIn.forIn s b f = ForIn.forIn s.toArray b f := by
  show s.forIn b f = _
  unfold FlatSet.forIn
  split
  · rw [Table.forAll_eq (k := fun p => f p.1) (fun _ _ _ => rfl), ← Array.forIn_toList, toList_toArray', forIn_map]
  · rfl

/-! ## Folds and copies -/

@[inline] def toList (s : FlatSet α) : List α := s.toArray.toList

theorem mem_toList {s : FlatSet α} {x : α} : x ∈ s.toList ↔ x ∈ s := Array.mem_toList_iff.trans mem_toArray
theorem forIn_eq_forIn_toList {m : Type → Type} {β : Type} [Monad m] {s : FlatSet α} {f : α → β → m (ForInStep β)} {b : β} :
    ForIn.forIn s b f = ForIn.forIn s.toList b f := by rw [forIn_eq_forIn_toArray', toList, Array.forIn_toList]

set_folds FlatSet α
set_operations FlatSet α

/-- The elements, in the order of their slots. -/
@[inline] def toFlatArray (s : @& FlatSet α) : FlatArray α := s.fold .push (.emptyWithCapacity s.size)
@[inline] def toArrayFast (s : FlatSet α) : Array α := s.fold .push (.emptyWithCapacity s.size)

theorem fold_eq {β : Type} {f : β → α → β} {b : β} {s : FlatSet α} : s.fold f b = s.toArray.foldl f b := by
  rw [fold_eq_foldl_toList, toList, Array.foldl_toList]

@[simp, grind =] theorem toArray_toFlatArray {s : FlatSet α} : s.toFlatArray.toArray = s.toArray := by
  rw [toFlatArray, fold_eq, FlatArray.toArray_foldl FlatArray.push_hom]
  simpa using Array.foldl_push_eq_append (f := id) (as := s.toArray) (bs := #[]) rfl

theorem toArrayFast_eq {s : FlatSet α} : s.toArrayFast = s.toArray := by
  rw [toArrayFast, fold_eq]; simpa using Array.foldl_push_eq_append (f := id) (as := s.toArray) (bs := #[]) rfl

@[csimp] theorem toArray_eq_toArrayFast : @toArray = @toArrayFast := by funext α _ s; exact toArrayFast_eq.symm

@[simp, grind =] theorem mem_toFlatArray {s : FlatSet α} {x : α} : x ∈ s.toFlatArray ↔ x ∈ s := by
  rw [FlatArray.mem_def, toArray_toFlatArray, mem_toArray]

end FlatSet
