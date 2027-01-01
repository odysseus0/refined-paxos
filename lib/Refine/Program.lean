module

public import Refine.Containers
public import Refine.Yield

@[expose] public section

/-! # A program for the next states, and its search

`next` of a `Program` doesn't make a list: it puts the next states right into the array of the search. What it stands for are the steps `P.Next`, and the search is the one of [`Search`](Search.lean). -/

/-- Where to start, what comes next, and what is good. -/
structure Program (τ : Type) [Flat τ] where
  start : τ
  next : τ → Yield τ
  safe : τ → Bool

namespace Program
open Refinement Refinement.Relation
variable {τ : Type} [Flat τ] {P : Program τ}

/-- Which steps there are. -/
def Next (P : Program τ) (s t : τ) : Prop := t ∈ P.next s
/-- The states that can be reached. -/
abbrev Reachable (P : Program τ) : Set τ := ReflTransGen P.Next P.start
def Good (P : Program τ) : Set τ := {t | P.safe t = true}

/-- The search with a flat table and one array. -/
@[inline] def bfs (P : Program τ) (room : Nat := 0) : Nat × Bool :=
  (Refinement.bfs (fun s a => (P.next s).run a) P.safe ((FlatSet.emptyWithCapacity room).insert P.start) (FlatArray.empty.push P.start) .empty true).get (bfs_isSome ..)

theorem bfs_verdict {room : Nat} : Verdict P.Reachable P.Good (P.bfs room) := by
  refine bfs_right (next := P.Next) (T := FlatSet τ) (L := FlatArray τ) (fun _ _ _ => Yield.mem_run) _ _ _ _ _ (Option.some_get _).symm ({P.start}, {P.start}) (fun x => by simp) ⟨fun y => ?_, fun y => by simp, by simp⟩ .init
  exact FlatSet.mem_insert'.trans (or_iff_left FlatSet.not_mem_emptyWithCapacity)

end Program
