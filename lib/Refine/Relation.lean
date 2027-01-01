module

public import Refine.Standard

@[expose] public section

/-! # One notion: a packed value stands for a value

That is a relation, `R c a`. A function on packed values is right if related inputs give related outputs, written `R ⇒ S` (Mathlib's `Relator.LiftFun`). The rest follows from these two.
Mathlib has a relation for lists, `List.Forall₂`, one for options, `Option.Rel`, and one for multisets, `Multiset.Rel`. Pairs and sets are missing there, so they get their names in the same way. -/

namespace Refinement
open Relator Refinement.Relation

variable {A B C D E F : Type}

/-- Pairs, part by part. Isabelle's `rel_prod`. -/
def Prod.Rel (R : C → A → Prop) (S : D → B → Prop) (p : C × D) (q : A × B) : Prop := R p.1 q.1 ∧ S p.2 q.2
/-- Each member of one set has a partner in the other: the Egli–Milner lifting, Isabelle's `rel_set`. -/
def Set.Rel (R : C → A → Prop) (X : Set C) (Y : Set A) : Prop := (∀ c ∈ X, ∃ a ∈ Y, R c a) ∧ ∀ a ∈ Y, ∃ c ∈ X, R c a

/-! ## Steps chain -/
variable {R : C → B → Prop} {R' : B → A → Prop} {S : D → E → Prop} {S' : E → F → Prop}

theorem Relator.LiftFun.comp {f : C → D} {g : B → E} {h : A → F} (h₁ : (R ⇒ S) f g) (h₂ : (R' ⇒ S') g h) : (Comp R R' ⇒ Comp S S') f h :=
  fun _ _ ⟨_, hr, hr'⟩ => ⟨_, h₁ hr, h₂ hr'⟩
theorem Set.Rel.comp {X Y Z} (h₁ : Set.Rel R X Y) (h₂ : Set.Rel R' Y Z) : Set.Rel (Comp R R') X Z :=
  ⟨fun c hc => let ⟨b, hb, r⟩ := h₁.1 c hc; let ⟨a, ha, r'⟩ := h₂.1 b hb; ⟨a, ha, b, r, r'⟩,
   fun a ha => let ⟨b, hb, r'⟩ := h₂.2 a ha; let ⟨c, hc, r⟩ := h₁.2 b hb; ⟨c, hc, b, r, r'⟩⟩
theorem Relator.BiUnique.flip (h : BiUnique R) : BiUnique (flip R) := ⟨fun _ _ _ h₁ h₂ => h.2 h₁ h₂, fun _ _ _ h₁ h₂ => h.1 h₁ h₂⟩
theorem Relator.BiUnique.comp (h₁ : BiUnique R) (h₂ : BiUnique R') : BiUnique (Comp R R') :=
  ⟨fun _ _ _ ⟨_, r, s⟩ ⟨_, r', s'⟩ => h₁.1 r (h₂.1 s s' ▸ r'), fun _ _ _ ⟨_, r, s⟩ ⟨_, r', s'⟩ => h₂.2 s (h₁.2 r r' ▸ s')⟩
/-- For steps, both at once: this is CSLib's `IsBisimulation.comp`. -/
theorem Relator.LiftFun.comp_rel {f : C → C → Prop} {g : B → B → Prop} {h : A → A → Prop} (h₁ : (R ⇒ Set.Rel R) f g) (h₂ : (R' ⇒ Set.Rel R') g h) : (Comp R R' ⇒ Set.Rel (Comp R R')) f h :=
  fun _ _ r => let ⟨_, x, y⟩ := LiftFun.comp h₁ h₂ r; Set.Rel.comp x y

end Refinement
