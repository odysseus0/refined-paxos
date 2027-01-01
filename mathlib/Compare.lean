import Cslib.Foundations.Semantics.LTS.Bisimulation
import Cslib.Foundations.Semantics.LTS.Simulation
import Mathlib.Data.List.Forall2
import Mathlib.Data.Set.Card
import Refine.Standard

/-! # The copies say the same as Mathlib and CSLib

One theorem for each definition of [`Refine/Standard.lean`](../lib/Refine/Standard.lean): on the left is the copy, on the right the original. So a theorem that the library proves in these words is one in Mathlib's.
`rfl` says that the two are the same by definition. -/

namespace Compare
variable {α β γ δ : Type}

/-! ## Mathlib: sets

There a set is a structure around a predicate, and in the copy it is the predicate itself. `set` goes from one to the other, and each word means the same on both sides. -/

/-- The same set in Mathlib's type. -/
def set (S : Refinement.Set α) : Set α := {x | x ∈ S}
theorem mem_set {S : Refinement.Set α} {x : α} : x ∈ set S ↔ x ∈ S := .rfl
theorem set_bijective : Function.Bijective (set (α := α)) :=
  ⟨fun _ _ h => Refinement.Set.ext fun x => Set.ext_iff.mp h x, fun S => ⟨Refinement.setOf (· ∈ S), rfl⟩⟩

theorem setOf {p : α → Prop} : set (Refinement.setOf p) = {x | p x} := rfl
theorem empty : set (∅ : Refinement.Set α) = ∅ := rfl
theorem insert {x : α} {S : Refinement.Set α} : set (Insert.insert x S) = Insert.insert x (set S) := rfl
theorem singleton {x : α} : set ({x} : Refinement.Set α) = {x} := rfl
theorem union {S T : Refinement.Set α} : set (S ∪ T) = set S ∪ set T := rfl
theorem sdiff {S T : Refinement.Set α} : set (S \ T) = set S \ set T := rfl

theorem finite {S : Refinement.Set α} : S.Finite ↔ (set S).Finite := by
  classical
  constructor
  · rintro ⟨l, hl⟩; exact l.toFinset.finite_toSet.subset fun x hx => List.mem_toFinset.mpr ((hl x).mpr hx)
  · exact fun h => ⟨h.toFinset.toList, fun x => Finset.mem_toList.trans h.mem_toFinset⟩

/-- **The number of members is the same number,** also for an infinite set, where both say 0. -/
theorem ncard {S : Refinement.Set α} : S.ncard = (set S).ncard := by
  by_cases h : (set S).Finite
  · exact (Refinement.Set.ncard_eq h.toFinset.nodup_toList fun x => Finset.mem_toList.trans h.mem_toFinset).trans
      ((Finset.length_toList _).trans (Set.ncard_eq_toFinset_card _ h).symm)
  · rw [Set.Infinite.ncard h, Refinement.Set.ncard, dif_neg fun ⟨l, _, hl⟩ => h (finite.mp ⟨l, hl⟩)]

/-! ## Mathlib: relations and functions -/

theorem liftFun : @Refinement.Relator.LiftFun α β γ δ = @Relator.LiftFun α β γ δ := rfl
theorem leftUnique : @Refinement.Relator.LeftUnique α β = @Relator.LeftUnique α β := rfl
theorem rightUnique : @Refinement.Relator.RightUnique α β = @Relator.RightUnique α β := rfl
theorem biUnique : @Refinement.Relator.BiUnique α β = @Relator.BiUnique α β := rfl
theorem comp : @Refinement.Relation.Comp α β γ = @Relation.Comp α β γ := rfl
theorem reflTransGen {r : α → α → Prop} {a b : α} : Refinement.Relation.ReflTransGen r a b ↔ Relation.ReflTransGen r a b := by
  constructor <;> intro h <;> induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h
theorem reflGen {r : α → α → Prop} {a b : α} : Refinement.Relation.ReflGen r a b ↔ Relation.ReflGen r a b :=
  ⟨fun | .refl => .refl | .single h => .single h, fun | .refl => .refl | .single h => .single h⟩
theorem forall₂ {R : α → β → Prop} {l : List α} {k : List β} : Refinement.List.Forall₂ R l k ↔ List.Forall₂ R l k := by
  constructor <;> intro h <;> induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih
theorem update [DecidableEq α] {f : α → β} {a : α} {b : β} : Refinement.Function.update f a b = Function.update f a b := by
  funext x; simp [Refinement.Function.update, Function.update_apply]

/-! ## CSLib: transition systems -/

section
variable {State State₁ State₂ Label : Type}

/-- The same system in CSLib's type. -/
def lts (l : Refinement.Cslib.LTS State Label) : Cslib.LTS State Label := ⟨l.Tr⟩
theorem lts_surj (l : Cslib.LTS State Label) : ∃ l', lts l' = l := ⟨⟨l.Tr⟩, rfl⟩

variable {l : Refinement.Cslib.LTS State Label} {l₁ : Refinement.Cslib.LTS State₁ Label} {l₂ : Refinement.Cslib.LTS State₂ Label} {r : State₁ → State₂ → Prop}

theorem mTr {s t : State} {μs : List Label} : l.MTr s μs t ↔ (lts l).MTr s μs t := by
  constructor <;> intro h <;> induction h with
  | refl => exact .refl
  | stepL h _ ih => exact .stepL h ih
theorem canReach {s t : State} : l.CanReach s t ↔ (lts l).CanReach s t := exists_congr fun _ => mTr
theorem unlabelledTr {s t : State} : l.UnlabelledTr s t ↔ (lts l).UnlabelledTr s t := .rfl
theorem isSimulation : l₁.IsSimulation l₂ r ↔ (lts l₁).IsSimulation (lts l₂) r := .rfl
theorem isBisimulation : l₁.IsBisimulation l₂ r ↔ (lts l₁).IsBisimulation (lts l₂) r := .rfl
end

end Compare
