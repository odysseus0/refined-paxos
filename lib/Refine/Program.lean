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

open Relator in
/-- **For a packed state that is read by a function,** such as a record without the fields that follow from the rest: read back, the start is the start, and the next states are the next ones. What holds in each state that the program reaches may be used. -/
theorem verdict_of_read {σ : Type} {read : τ → σ} (inj : ∀ s t, P.Reachable s → P.Reachable t → read s = read t → s = t) {step : σ → σ → Prop} {s₀ : σ} {Good : Set σ} (start : read P.start = s₀)
    (next : ∀ s, P.Reachable s → ∀ t, step (read s) t ↔ ∃ u ∈ P.next s, read u = t) (good : ∀ s, P.Reachable s → (P.safe s = true ↔ Good (read s))) {r : Nat × Bool} (h : Verdict P.Reachable P.Good r) :
    Verdict (ReflTransGen step s₀) Good r := by
  have steps : (br read P.Reachable ⇒ Set.Rel (br read P.Reachable)) P.Next step := by
    rintro s _ ⟨hs, rfl⟩
    exact ⟨fun u hu => ⟨_, (next s hs _).mpr ⟨u, hu, rfl⟩, .tail hs hu, rfl⟩, fun t ht => let ⟨u, hu, e⟩ := (next s hs t).mp ht; ⟨u, hu, .tail hs hu, e⟩⟩
  exact h.refine (R := br read P.Reachable) ⟨fun _ _ _ ⟨h, e⟩ ⟨h', e'⟩ => inj _ _ h h' (e.trans e'.symm), fun _ _ _ ⟨_, e⟩ ⟨_, e'⟩ => e.symm.trans e'⟩ (rel_reflGen steps) ⟨.refl, start⟩
    fun s _ ⟨hs, e⟩ => e ▸ good s hs

end Program
