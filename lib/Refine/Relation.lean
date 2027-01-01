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

/-- `br α I`: the packed value `c` is in order, `I c`, and it is read as `α c`. The name and the letters are from Isabelle's Refinement Framework: an abstraction function and an invariant. -/
def br (α : C → A) (I : C → Prop := fun _ => True) (c : C) (a : A) : Prop := I c ∧ α c = a

/-- **Where the reading is a function, `⇒` is an equation.** So the laws of `Flat`, such as `(a.push x).toArray = a.toArray.push x`, are rules already. -/
theorem br_iff {α : C → A} {β : D → B} {f : C → D} {g : A → B} : (br α ⇒ br β) f g ↔ ∀ c, β (f c) = g (α c) :=
  ⟨fun h _ => (h ⟨trivial, rfl⟩).2, fun h _ _ ⟨_, e⟩ => ⟨trivial, e ▸ h _⟩⟩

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

/-! ## Operations on sets, each with its rule

A set of packed values stands for a set of values. Whether something is in it needs one packed form for each value, and nothing else does. -/
variable {R : C → A → Prop}

theorem rel_insert : (R ⇒ Set.Rel R ⇒ Set.Rel R) (insert · ·) (insert · ·) := fun c a r _ _ h =>
  ⟨fun _ hx => hx.elim (fun e => ⟨a, .inl rfl, e ▸ r⟩) fun hx => let ⟨y, hy, r⟩ := h.1 _ hx; ⟨y, .inr hy, r⟩,
   fun _ hy => hy.elim (fun e => ⟨c, .inl rfl, e ▸ r⟩) fun hy => let ⟨x, hx, r⟩ := h.2 _ hy; ⟨x, .inr hx, r⟩⟩
theorem rel_union : (Set.Rel R ⇒ Set.Rel R ⇒ Set.Rel R) (· ∪ ·) (· ∪ ·) := fun _ _ h _ _ h' =>
  ⟨fun _ hx => hx.elim (fun hx => let ⟨y, hy, r⟩ := h.1 _ hx; ⟨y, .inl hy, r⟩) fun hx => let ⟨y, hy, r⟩ := h'.1 _ hx; ⟨y, .inr hy, r⟩,
   fun _ hy => hy.elim (fun hy => let ⟨x, hx, r⟩ := h.2 _ hy; ⟨x, .inl hx, r⟩) fun hy => let ⟨x, hx, r⟩ := h'.2 _ hy; ⟨x, .inr hx, r⟩⟩
/-- To take a set away, one has to see which are equal. -/
theorem rel_sdiff (one : BiUnique R) : (Set.Rel R ⇒ Set.Rel R ⇒ Set.Rel R) (· \ ·) (· \ ·) := fun _ _ h _ _ h' =>
  ⟨fun c ⟨hc, hn⟩ => let ⟨a, ha, r⟩ := h.1 c hc; ⟨a, ⟨ha, fun ha => let ⟨_, hc, r'⟩ := h'.2 a ha; hn (one.1 r' r ▸ hc)⟩, r⟩,
   fun a ⟨ha, hn⟩ => let ⟨c, hc, r⟩ := h.2 a ha; ⟨c, ⟨hc, fun hc => let ⟨_, ha, r'⟩ := h'.1 c hc; hn (one.2 r' r ▸ ha)⟩, r⟩⟩
theorem rel_mem (one : BiUnique R) : (R ⇒ Set.Rel R ⇒ Iff) (fun c X => c ∈ X) (fun a Y => a ∈ Y) := fun c a r _ _ h =>
  ⟨fun hc => let ⟨_, ha, r'⟩ := h.1 c hc; one.2 r r' ▸ ha, fun ha => let ⟨_, hc, r'⟩ := h.2 a ha; one.1 r r' ▸ hc⟩

end Refinement
