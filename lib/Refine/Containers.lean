module

public import Refine.Search
public import Flat.Set
public import Flat.SetOps
public import Flat.Map
public import Flat.MapOps
public import Flat.Erase

@[expose] public section

/-! # The containers of the search

First Lean's own, for any states. Then a flat table and one array, for states of a fixed number of words: that is where packing pays a second time, because only such states can lie in one block of memory. -/

namespace Refinement
open Relator Refinement.Relation
variable {τ : Type}

section
variable [BEq τ] [LawfulBEq τ] [Hashable τ]

@[inline] def insertNew1 (r : Std.HashSet τ × Array τ) (x : τ) : Std.HashSet τ × Array τ := let (old, s) := r.1.containsThenInsert x; (s, if old then r.2 else r.2.push x)

theorem mem_insertNew1 {l : List τ} : ∀ {r : Std.HashSet τ × Array τ} {x : τ}, (x ∈ (l.foldl insertNew1 r).1 ↔ x ∈ r.1 ∨ x ∈ l) ∧ (x ∈ (l.foldl insertNew1 r).2 ↔ x ∈ r.2 ∨ x ∈ l ∧ x ∉ r.1) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    intro r x
    rw [List.foldl_cons, ih.1, ih.2]
    simp only [insertNew1, Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd, Std.HashSet.mem_insert, List.mem_cons, beq_iff_eq]
    by_cases h : y ∈ r.1 <;> simp only [Std.HashSet.contains_iff_mem.mpr, h, Std.HashSet.contains_eq_false_iff_not_mem.mpr, ite_true, Bool.false_eq_true, ite_false, Array.mem_push, not_false_iff] <;> grind

@[inline] instance : Containers (Std.HashSet τ) (Array τ) τ where
  singleton x := ((∅ : Std.HashSet τ).insert x, #[x])
  isEmpty a := a.isEmpty
  clear a := a.shrink 0
  foldl f b a := a.foldl f b
  insertNew t xs out := xs.foldl insertNew1 (t, out)
  size t := t.size
  singleton_right x := ⟨fun y => by simpa using eq_comm, fun y => by simp⟩
  isEmpty_iff a := by rw [Array.isEmpty_iff]; exact ⟨fun h => by simp [h], fun h => Array.eq_empty_iff_forall_not_mem.mpr h⟩
  clear_right a := fun x => by simp
  insertNew_right t X h1 xs Y h2 out Z h3 := by
    show Prod.Rel _ _ (xs.foldl insertNew1 (t, out)) _
    rw [← Array.foldl_toList]
    exact ⟨fun x => mem_insertNew1.1.trans (or_congr (h1 x) (Array.mem_toList_iff.trans (h2 x))),
      fun x => mem_insertNew1.2.trans (or_congr (h3 x) (and_congr (Array.mem_toList_iff.trans (h2 x)) (not_congr (h1 x))))⟩
  foldl_eq a := ⟨a.toList, by simp, fun f b => (Array.foldl_toList f).symm⟩
  size_eq t := ⟨t.toList, by simpa [List.Nodup] using t.distinct_toList, by simp, by simp⟩
end

variable [Flat τ]

@[inline] instance : Containers (FlatSet τ) (FlatArray τ) τ where
  singleton x := ((∅ : FlatSet τ).insert x, FlatArray.empty.push x)
  isEmpty a := !decide (0 < a.size)
  clear a := a.clear
  foldl f b a := a.foldl f b
  insertNew t xs out := t.insertNew xs out
  size t := t.size
  singleton_right x := ⟨fun y => by simpa using eq_comm, fun y => by simp⟩
  isEmpty_iff a := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun h x hx => h (FlatArray.size_pos_of_mem hx), fun h h' => h _ (FlatArray.mem_def.mpr (Array.getElem_mem (by simpa using h')))⟩
  clear_right a := fun x => ⟨fun h => absurd (FlatArray.size_pos_of_mem h) (by simp), False.elim⟩
  insertNew_right t X h1 xs Y h2 out Z h3 :=
    ⟨fun x => FlatSet.mem_insertNew.trans (or_congr (h1 x) (h2 x)), fun x => FlatSet.mem_insertNew_out.trans (or_congr (h3 x) (and_congr (h2 x) (not_congr (h1 x))))⟩
  foldl_eq a := ⟨a.toArray.toList, by simp [FlatArray.mem_def], fun f b => by rw [FlatArray.foldl_eq, Array.foldl_toList]⟩
  size_eq t := ⟨t.toArray.toList, FlatSet.nodup_toArray, by simp, by simp⟩

/-- **A search with the flat table ends**, because there are only so many states of a fixed number of words. -/
theorem bfs_isSome {run : τ → FlatArray τ → FlatArray τ} {good : τ → Bool} (visited : FlatSet τ) (frontier found : FlatArray τ) (ok : Bool) : (bfs run good visited frontier found ok).isSome := by
  rw [bfs]
  split
  · rfl
  · next h => exact bfs_isSome ..
termination_by (2 ^ (64 * Flat.words τ) - visited.size, frontier.size)
decreasing_by
  rename_i h
  have hf : 0 < frontier.size := by simpa [Containers.isEmpty, Nat.pos_iff_ne_zero] using h
  generalize hq : Containers.insertNew (T := FlatSet τ) (L := FlatArray τ) _ _ _ = q
  have h1 : q.1.size + frontier.clear.size = visited.size + q.2.size := hq ▸ FlatSet.size_insertNew
  have h2 := FlatSet.size_le (s := q.1)
  rw [FlatArray.size_clear] at h1
  rcases Nat.eq_zero_or_pos q.2.size with e | e
  · rw [show q.1.size = visited.size by omega, e]; exact Prod.Lex.right _ hf
  · exact Prod.Lex.left _ _ (by omega)

/-! ## The rule of the table, and how it chains with the rule of the state

First for a set, with any elements that the table can hold. If these stand for values by `R`, the same table stands for a set of values: this is `Comp`, and its rules follow from the two. Only the question whether something is in it needs `BiUnique`. -/

theorem FlatSet.insert_right : (Eq ⇒ Represents ⇒ Represents) (fun x (t : FlatSet τ) => t.insert x) (insert · ·) := by
  rintro x _ rfl t X h y; exact FlatSet.mem_insert'.trans (or_congr_right (h y))
theorem FlatSet.contains_right : (Eq ⇒ Represents ⇒ fun b p => b = true ↔ p) (fun x (t : FlatSet τ) => t.contains x) (fun x X => x ∈ X) := by
  rintro x _ rfl t X h; exact FlatSet.contains_iff_mem.trans (h x)

section
variable {A : Type} {R : τ → A → Prop}

/-- A table of packed elements stands for a set of values. -/
def FlatSet.Rel (R : τ → A → Prop) : FlatSet τ → Set A → Prop := Comp Represents (Set.Rel R)

theorem FlatSet.rel_insert : (R ⇒ FlatSet.Rel R ⇒ FlatSet.Rel R) (fun x t => t.insert x) (insert · ·) :=
  fun _ _ r _ _ ⟨_, h, h'⟩ => ⟨_, FlatSet.insert_right rfl h, Refinement.rel_insert r h'⟩
theorem FlatSet.rel_contains (one : BiUnique R) : (R ⇒ FlatSet.Rel R ⇒ fun b p => b = true ↔ p) (fun x t => t.contains x) (fun a X => a ∈ X) :=
  fun _ _ r _ _ ⟨_, h, h'⟩ => (FlatSet.contains_right rfl h).trans (rel_mem one r h')
/-- With a list at once, as the search does it: the new table, and what wasn't in the old one. -/
theorem FlatSet.rel_insertNew (one : BiUnique R) {t : FlatSet τ} {X : Set A} {xs : FlatArray τ} {Y : Set A} (h : FlatSet.Rel R t X) (h' : Comp Represents (Set.Rel R) xs Y) :
    Prod.Rel (FlatSet.Rel R) (Comp Represents (Set.Rel R)) (t.insertNew xs .empty) (X ∪ Y, Y \ X) := by
  obtain ⟨X', h1, h2⟩ := h; obtain ⟨Y', h3, h4⟩ := h'
  have e : Represents (.empty : FlatArray τ) ∅ := fun x => by simp
  have ⟨a, b⟩ := Containers.insertNew_right h1 h3 e
  exact ⟨⟨_, a, rel_union h2 h4⟩, _, fun x => (b x).trans (or_iff_right id), rel_sdiff one h4 h2⟩
end

/-! ## The same for a map -/

section
variable {κ ν A : Type} [Flat κ] [Flat ν]

/-- A table with values stands for a function to `Option`. -/
def FlatMap.Represents (t : FlatMap κ ν) (f : κ → Option ν) : Prop := ∀ x, t[x]? = f x

theorem FlatMap.insert_right : (Eq ⇒ Eq ⇒ FlatMap.Represents ⇒ FlatMap.Represents) (fun x v (t : FlatMap κ ν) => t.insert x v) (fun x v f => Function.update f x (some v)) := by
  rintro x _ rfl v _ rfl t f h y
  have p := _root_.FlatMap.put_insert (m := t) (k := x) (v := v)
  show (t.insert x v)[y]? = Function.update f x (some v) y
  rw [_root_.FlatMap.getElem?_eq_look, Function.update]; split
  · next e => exact e ▸ p.self
  · next e => exact (p.other y e).trans (_root_.FlatMap.getElem?_eq_look.symm.trans (h y))
end

end Refinement
