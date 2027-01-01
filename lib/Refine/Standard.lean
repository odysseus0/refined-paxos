/-
The definitions on `Set`, `Relator`, `Relation`, `List.Forall₂` and `Function.update` are those of Mathlib: copyright (c) 2014 Parikshit Khanna, (c) 2016 Jeremy Avigad, Johannes Hölzl and Microsoft Corporation, (c) 2017 and 2018 Johannes Hölzl, (c) 2023 Peter Nelson.
`LTS` and what is about it are those of CSLib, `Cslib/Foundations/Semantics/LTS/{Basic,Simulation,Bisimulation}.lean` at commit d71c08053d, copyright (c) 2025 Fabrizio Montesi.
Both are released under the Apache 2.0 license, https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Std

@[expose] public section

/-! # The standard words, from Mathlib and CSLib

Copied, because the library depends on neither: CSLib needs all of Mathlib, and both need another version of Lean. They are in the namespace `Refinement`, so that a project can have this library and Mathlib. **[`mathlib/`](../../mathlib/README.md) proves that each says the same as the one it copies.** A set is a predicate here, and Mathlib now puts a structure around one. -/

namespace Refinement

/-- A set is the question whether something is in it. -/
def Set (α : Type) := α → Prop
def setOf {α : Type} (p : α → Prop) : Set α := p
scoped macro (priority := low) "{" x:ident " | " p:term "}" : term => `(setOf fun $x => $p)

namespace Set
instance {α} : Membership α (Set α) := ⟨fun S x => S x⟩
instance {α} : EmptyCollection (Set α) := ⟨fun _ => False⟩
instance {α} : Insert α (Set α) := ⟨fun x S y => y = x ∨ y ∈ S⟩

@[simp, grind =] theorem mem_insert_iff {α} {S : Set α} {x y : α} : y ∈ (insert x S : Set α) ↔ y = x ∨ y ∈ S := Iff.rfl
@[simp, grind =] theorem mem_empty_iff_false {α} (x : α) : x ∈ (∅ : Set α) ↔ False := Iff.rfl
theorem ext {α} {S T : Set α} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := funext fun x => propext (h x)
variable {α : Type}

instance : Union (Set α) := ⟨fun X Y => {x | x ∈ X ∨ x ∈ Y}⟩
instance : SDiff (Set α) := ⟨fun X Y => {x | x ∈ X ∧ x ∉ Y}⟩
instance : Singleton α (Set α) := ⟨fun a => {x | x = a}⟩

@[simp] theorem mem_setOf_eq {p : α → Prop} {a : α} : (a ∈ {x | p x}) = p a := rfl
@[simp] theorem mem_union {X Y : Set α} {x : α} : x ∈ X ∪ Y ↔ x ∈ X ∨ x ∈ Y := Iff.rfl
@[simp] theorem mem_sdiff {X Y : Set α} {x : α} : x ∈ X \ Y ↔ x ∈ X ∧ x ∉ Y := Iff.rfl
@[simp] theorem mem_singleton_iff {x a : α} : x ∈ ({a} : Set α) ↔ x = a := Iff.rfl

def Finite (X : Set α) : Prop := ∃ l : List α, ∀ x, x ∈ l ↔ x ∈ X
open Classical in
/-- How many members a finite set has, and 0 for an infinite one. -/
noncomputable def ncard (X : Set α) : Nat := if h : ∃ l : List α, l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ X then h.choose.length else 0

theorem ncard_eq {X : Set α} {l : List α} (hd : l.Nodup) (hl : ∀ x, x ∈ l ↔ x ∈ X) : X.ncard = l.length := by
  have h : ∃ l : List α, l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ X := ⟨l, hd, hl⟩
  rw [ncard, dite_eq_left h]
  exact ((List.perm_ext_iff_of_nodup h.choose_spec.1 hd).mpr fun x => (h.choose_spec.2 x).trans (hl x).symm).length_eq

theorem Finite.exists_nodup {X : Set α} (h : X.Finite) : ∃ l : List α, l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ X := by
  classical
  obtain ⟨l, hl⟩ := h
  suffices ∀ l : List α, ∃ k : List α, k.Nodup ∧ ∀ x, x ∈ k ↔ x ∈ l from let ⟨k, hd, hk⟩ := this l; ⟨k, hd, fun x => (hk x).trans (hl x)⟩
  intro l; induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨k, hd, hk⟩ := ih
    by_cases h : a ∈ k
    · exact ⟨k, hd, by grind⟩
    · exact ⟨a :: k, List.nodup_cons.mpr ⟨h, hd⟩, by grind⟩
end Set

namespace Relator
variable {α β γ δ : Type}

/-- Related inputs give related outputs. -/
def LiftFun (R : α → β → Prop) (S : γ → δ → Prop) (f : α → γ) (g : β → δ) : Prop := ∀ ⦃a b⦄, R a b → S (f a) (g b)
scoped infixr:40 " ⇒ " => LiftFun
def LeftUnique (R : α → β → Prop) : Prop := ∀ ⦃a b c⦄, R a c → R b c → a = b
def RightUnique (R : α → β → Prop) : Prop := ∀ ⦃a b c⦄, R a b → R a c → b = c
def BiUnique (R : α → β → Prop) : Prop := LeftUnique R ∧ RightUnique R
end Relator

namespace Relation
variable {α β γ : Type}

/-- One relation after the other. -/
def Comp (r : α → β → Prop) (p : β → γ → Prop) (a : α) (c : γ) : Prop := ∃ b, r a b ∧ p b c

/-- No step, or some steps one after the other. -/
inductive ReflTransGen (r : α → α → Prop) (a : α) : α → Prop
  | refl : ReflTransGen r a a
  | tail {b c} : ReflTransGen r a b → r b c → ReflTransGen r a c
/-- No step, or one. -/
inductive ReflGen (r : α → α → Prop) (a : α) : α → Prop
  | refl : ReflGen r a a
  | single {b} : r a b → ReflGen r a b

theorem reflTransGen_reflGen {r : α → α → Prop} : ReflTransGen (ReflGen r) = ReflTransGen r := funext fun a => funext fun b => propext <| by
  constructor <;> intro h
  · induction h with
    | refl => exact .refl
    | tail _ h ih => cases h with | refl => exact ih | single h => exact .tail ih h
  · induction h with
    | refl => exact .refl
    | tail _ h ih => exact .tail ih (.single h)
end Relation

/-- Two lists have related elements, place by place. -/
inductive List.Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {a b l₁ l₂} : R a b → Forall₂ R l₁ l₂ → Forall₂ R (a :: l₁) (b :: l₂)


open Classical in
/-- `f` with another value at `a`. -/
noncomputable def Function.update {α β : Type} (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x

namespace Cslib

/-- A labelled transition system: which steps there are, and what each is called. -/
structure LTS (State Label : Type) where
  Tr : State → Label → State → Prop

namespace LTS
variable {State State₁ State₂ Label : Type}

/-- Several steps, one after the other. -/
inductive MTr (lts : LTS State Label) : State → List Label → State → Prop
  | refl {s} : lts.MTr s [] s
  | stepL {s₁ μ s₂ μs s₃} : lts.Tr s₁ μ s₂ → lts.MTr s₂ μs s₃ → lts.MTr s₁ (μ :: μs) s₃

def CanReach (lts : LTS State Label) (s₁ s₂ : State) : Prop := ∃ μs, lts.MTr s₁ μs s₂

/-- Whatever one system does in a state, the other does in the related state, under the same name, and the results are related again. -/
def IsBisimulation (lts₁ : LTS State₁ Label) (lts₂ : LTS State₂ Label) (r : State₁ → State₂ → Prop) : Prop :=
  ∀ ⦃s₁ s₂⦄, r s₁ s₂ → ∀ μ,
    (∀ s₁', lts₁.Tr s₁ μ s₁' → ∃ s₂', lts₂.Tr s₂ μ s₂' ∧ r s₁' s₂') ∧
    (∀ s₂', lts₂.Tr s₂ μ s₂' → ∃ s₁', lts₁.Tr s₁ μ s₁' ∧ r s₁' s₂')


/-- A step, by any name. -/
def UnlabelledTr (lts : LTS State Label) : State → State → Prop := fun s₁ s₂ => ∃ μ, lts.Tr s₁ μ s₂
/-- Whatever the first system does in a state, the second does in the related state. -/
def IsSimulation (lts₁ : LTS State₁ Label) (lts₂ : LTS State₂ Label) (r : State₁ → State₂ → Prop) : Prop :=
  ∀ ⦃s₁ s₂⦄, r s₁ s₂ → ∀ μ s₁', lts₁.Tr s₁ μ s₁' → ∃ s₂', lts₂.Tr s₂ μ s₂' ∧ r s₁' s₂'

end LTS
end Cslib

end Refinement
