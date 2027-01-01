module

public import Refine.Search
public import Flat.Set
public import Flat.Ops

@[expose] public section

/-! # The containers of the search

A flat table and one array, for states of a fixed number of words. That is where packing pays a second time, because only such states can lie in one block of memory. -/

namespace Refinement
open Relator Refinement.Relation
variable {τ : Type} [Flat τ]

@[inline] instance : Containers (FlatSet τ) (FlatArray τ) τ where
  singleton x := ((∅ : FlatSet τ).insert x, FlatArray.empty.push x)
  isEmpty a := !decide (0 < a.size)
  clear a := a.clear
  foldl f b a := a.foldl f b
  insertNew t xs out := t.insertNew xs out
  size t := t.size
  singleton_right x := ⟨fun y => FlatSet.mem_insert'.trans (or_iff_left FlatSet.not_mem_emptyWithCapacity), fun y => by simp⟩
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

end Refinement
