module

public import Refine.System

@[expose] public section

/-! # Searching, written once

A search is a step on two sets: the visited states, and the frontier, which are those to go on from. Each step takes some of the frontier, and **which ones doesn't matter for the answer.** So every search refines the same step, and chooses the order:

| Search | What it takes at once |
|---|---|
| `bfs`, breadth first | the whole frontier |
| [`sweep`](Sweep.lean), one pass | the lowest number that is ahead, and at the end those that are left, one at a time |

Then come the containers that hold the members of these sets, and the packing of a state. Each is a refinement of its own, with a rule of its own, and the rules chain:

| Refined | From | To | Its rule |
|---|---|---|---|
| The question | `ReflTransGen`, what can be reached | steps on two sets | `SearchInv.done` |
| The order | some of the frontier | all of it, or the lowest number | `SearchInv.step` holds for any |
| The containers | two sets | a hash set and a list, a flat table and one array, or one bit for each number | `Containers`, laws about membership. For bits `marked_add` |
| The state | a value | a few words | related steps. `Verdict.refine` |
-/

namespace Refinement
open Relator Refinement.Relation
variable {σ τ T L : Type}

/-! ## On sets -/

/-- Take the states `X` out of the frontier, and put their next states in, but for those that were visited before. -/
def searchStep (next : σ → σ → Prop) (X : Set σ) : Set σ × Set σ → Set σ × Set σ := fun (visited, frontier) =>
  let found := {t | ∃ s ∈ X, next s t}
  (visited ∪ found, (frontier \ X) ∪ (found \ visited))

/-- The invariant of any search. -/
structure SearchInv (next : σ → σ → Prop) (s₀ : σ) (p : Set σ × Set σ) : Prop where
  start : s₀ ∈ p.1
  reach : ∀ s ∈ p.1, ReflTransGen next s₀ s
  sub : ∀ s ∈ p.2, s ∈ p.1
  closed : ∀ s ∈ p.1, s ∈ p.2 ∨ ∀ t, next s t → t ∈ p.1

variable {next : σ → σ → Prop} {Good : Set σ} {s₀ : σ} {p : Set σ × Set σ} {X : Set σ}

theorem SearchInv.init : SearchInv next s₀ ({s₀}, {s₀}) :=
  ⟨rfl, fun s h => by cases (h : s = s₀); exact .refl, fun _ => id, fun _ => .inl⟩

theorem SearchInv.step (h : SearchInv next s₀ p) (hX : ∀ s ∈ X, s ∈ p.2) : SearchInv next s₀ (searchStep next X p) := by
  obtain ⟨V, F⟩ := p
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4 hX
  refine ⟨.inl h1, ?_, ?_, fun s hs => ?_⟩
  · rintro t (h | ⟨s, hs, ht⟩)
    · exact h2 t h
    · exact .tail (h2 s (h3 s (hX s hs))) ht
  · rintro s (h | h)
    · exact .inl (h3 s h.1)
    · exact .inr h.1
  · by_cases hV : s ∈ V
    · by_cases hs' : s ∈ X
      · exact .inr fun t ht => .inr ⟨s, hs', ht⟩
      · exact (h4 s hV).imp (fun h => .inl ⟨h, hs'⟩) fun h t ht => .inl (h t ht)
    · exact .inl (.inr ⟨hs.resolve_left hV, hV⟩)

/-- **When the frontier is empty, the search has visited what can be reached.** -/
theorem SearchInv.done (h : SearchInv next s₀ p) (e : ∀ s, s ∉ p.2) : p.1 = ReflTransGen next s₀ :=
  Set.ext fun s => ⟨h.reach s, fun hs => mem_of_reflTransGen h.start (fun s hs => (h.closed s hs).resolve_left (e s)) hs⟩

/-- The states that were taken out so far are those that are visited and not in the frontier. -/
theorem SearchInv.taken (h : SearchInv next s₀ p) (hX : ∀ s ∈ X, s ∈ p.2) {s : σ} :
    s ∈ (searchStep next X p).1 \ (searchStep next X p).2 ↔ s ∈ p.1 \ p.2 ∨ s ∈ X := by
  obtain ⟨V, F⟩ := p
  have h3 := h.sub s
  have := hX s
  simp only [searchStep, Set.mem_sdiff, Set.mem_union, Set.mem_setOf_eq] at *
  grind

/-- A search under way that counts as it goes: `r` is the answer for the states that it has taken. -/
structure Searching (next : σ → σ → Prop) (good : σ → Bool) (s₀ : σ) (p : Set σ × Set σ) (r : Nat × Bool) : Prop where
  inv : SearchInv next s₀ p
  taken : Verdict (p.1 \ p.2) (good · = true) r

variable {good : σ → Bool} {n : Nat} {ok : Bool} {r : Nat × Bool}
theorem Searching.init : Searching next good s₀ ({s₀}, {s₀}) (0, true) :=
  ⟨.init, .of_list .nil (by simp) (by simp)⟩
theorem Searching.take (h : Searching next good s₀ p (n, ok)) {s : σ} (hs : s ∈ p.2) : Searching next good s₀ (searchStep next {s} p) (n + 1, ok && good s) :=
  have hX : ∀ t ∈ ({s} : Set σ), t ∈ p.2 := fun _ e => e ▸ hs
  ⟨h.inv.step hX, h.taken.insert (fun h => h.2 hs) fun _ => h.inv.taken hX⟩
theorem Searching.done (h : Searching next good s₀ p r) (e : ∀ s, s ∉ p.2) : Verdict (ReflTransGen next s₀) (good · = true) r ∧ p.1 = ReflTransGen next s₀ :=
  have he := h.inv.done e
  ⟨he ▸ (Set.ext fun s => ⟨(·.1), fun h => ⟨h, e s⟩⟩ : p.1 \ p.2 = p.1) ▸ h.taken, he⟩

/-! ## With containers -/

/-- A container represents the set of its members. -/
def Represents [Membership τ T] (t : T) (X : Set τ) : Prop := ∀ x, x ∈ t ↔ x ∈ X

/-- **All that the search asks of its containers:** `T` for the visited states, `L` for the frontier. Each law says which operation on sets it is. -/
class Containers (T L : Type) (τ : outParam Type) [Membership τ T] [Membership τ L] where
  singleton : τ → T × L
  isEmpty : L → Bool
  /-- nothing in it, and the room can be used again -/
  clear : L → L
  foldl {β : Type} : (β → τ → β) → β → L → β
  /-- put all of a list into the set, and add those that are new to another list -/
  insertNew : T → L → L → T × L
  size : T → Nat
  singleton_right x : Prod.Rel Represents Represents (singleton x) ({x}, {x})
  isEmpty_iff a : isEmpty a = true ↔ ∀ x, ¬ x ∈ a
  clear_right a : Represents (clear a) ∅
  insertNew_right : (Represents ⇒ Represents ⇒ Represents ⇒ Prod.Rel Represents Represents) insertNew fun X Y Z => (X ∪ Y, Z ∪ Y \ X)
  foldl_eq a : ∃ l : List τ, (∀ x, x ∈ l ↔ x ∈ a) ∧ ∀ {β : Type} (f : β → τ → β) b, foldl f b a = l.foldl f b
  size_eq t : ∃ l : List τ, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ t) ∧ size t = l.length

section
variable [Membership τ T] [Membership τ L] [Containers T L τ]
open Containers

/-- `run s` puts the next states of `s` into a list. `found` is an empty list with room. There is no result if the search doesn't end. -/
@[specialize] def bfs (run : τ → L → L) (good : τ → Bool) (visited : T) (frontier found : L) (ok : Bool) : Option (Nat × Bool) :=
  if isEmpty T frontier then some (size L visited, ok)
  else
    let r := foldl T (fun r s => (run s r.1, r.2 && good s)) (found, ok) frontier
    let q := insertNew visited r.1 (clear T frontier)
    bfs run good q.1 q.2 (clear T r.1) r.2
partial_fixpoint

variable {next : τ → τ → Prop} {run : τ → L → L} {good : τ → Bool} {s₀ : τ}

theorem foldl_run (hr : ∀ s a t, t ∈ run s a ↔ t ∈ a ∨ next s t) (l : List τ) : ∀ (found : L) (ok : Bool),
    let r := l.foldl (fun r s => (run s r.1, r.2 && good s)) (found, ok)
    (∀ t, t ∈ r.1 ↔ t ∈ found ∨ ∃ s ∈ l, next s t) ∧ (r.2 = true ↔ ok = true ∧ ∀ s ∈ l, good s = true) := by
  induction l with
  | nil => simp
  | cons s l ih =>
    intro found ok
    have ⟨h1, h2⟩ := ih (run s found) (ok && good s)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    exact ⟨fun t => (h1 t).trans (by rw [hr, or_assoc]), h2.trans (by rw [Bool.and_eq_true, and_assoc])⟩

/-- What the containers hold stands for the two sets, and the third part says whether all states that were taken are good. -/
structure BfsRel (good : τ → Bool) (p : T × L × Bool) (q : Set τ × Set τ) : Prop where
  visited : Represents p.1 q.1
  frontier : Represents p.2.1 q.2
  ok : p.2.2 = true ↔ ∀ s ∈ q.1 \ q.2, good s = true

/-- One round with containers is one step on sets, which takes the whole frontier. -/
theorem round_right (hr : ∀ s a t, t ∈ run s a ↔ t ∈ a ∨ next s t) {found : L} (hf : Represents found ∅) {visited : T} {frontier : L} {ok : Bool} {q} (h : BfsRel good (visited, frontier, ok) q) (inv : SearchInv next s₀ q) :
    let r := foldl T (fun r s => (run s r.1, r.2 && good s)) (found, ok) frontier
    let v := insertNew visited r.1 (clear T frontier)
    BfsRel good (v.1, v.2, r.2) (searchStep next q.2 q) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  obtain ⟨l, hl, e⟩ := foldl_eq (T := T) frontier
  have ⟨f1, f2⟩ := foldl_run hr (good := good) l found ok
  rw [← e] at f1 f2
  have hl s := (hl s).trans (h2 s)
  have new : Represents (foldl T (fun r s => (run s r.1, r.2 && good s)) (found, ok) frontier).1 {t | ∃ s ∈ q.2, next s t} := fun t =>
    (f1 t).trans ((or_iff_right ((hf t).trans Iff.rfl).mp).trans (exists_congr fun s => and_congr_left fun _ => hl s))
  have ⟨v1, v2⟩ := insertNew_right h1 new (clear_right (T := T) frontier)
  refine ⟨v1, fun t => (v2 t).trans (or_congr_left ⟨fun h => h.elim, fun h => h.2 h.1⟩), f2.trans ?_⟩
  simp only [inv.taken fun _ => id, h3, hl]; grind

theorem bfs_right (hr : ∀ s a t, t ∈ run s a ↔ t ∈ a ∨ next s t) : ∀ (visited : T) (frontier found : L) ok r, bfs run good visited frontier found ok = some r →
    ∀ q, Represents found ∅ → BfsRel good (visited, frontier, ok) q → SearchInv next s₀ q → Verdict (ReflTransGen next s₀) (good · = true) r := by
  refine bfs.partial_correctness run good _ ?_
  first | intro rec _ ih visited frontier found ok r e q hf h inv | intro rec ih visited frontier found ok r e q hf h inv
  split at e
  · next he =>
    cases e
    have he s (hs : s ∈ q.2) := (isEmpty_iff frontier).mp he s ((h.frontier s).mpr hs)
    obtain ⟨l, hd, hl, hn⟩ := size_eq (L := L) visited
    exact inv.done he ▸ hn ▸ .of_list hd (fun s => (hl s).trans (h.visited s)) (h.ok.trans ⟨fun H s hs => H s ⟨hs, he s⟩, fun H s hs => H s hs.1⟩)
  · exact ih _ _ _ _ r e _ (clear_right _) (round_right hr hf h inv) (inv.step fun _ => id)

/-- **The search gives the answer, with any containers.** -/
theorem bfs_verdict (hr : ∀ s a t, t ∈ run s a ↔ t ∈ a ∨ next s t) {found : L} (hf : Represents found ∅) {r} (h : bfs run good (singleton s₀ : T × L).1 (singleton (T := T) s₀).2 found true = some r) :
    Verdict (ReflTransGen next s₀) (good · = true) r :=
  bfs_right hr _ _ _ _ _ h _ hf ⟨(singleton_right s₀).1, (singleton_right s₀).2, by simp⟩ .init
end

end Refinement
