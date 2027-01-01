import Paxos.Facts

/-! # Second idea: a fact is a bit

So a state is one number, and a step sets one bit of it. -/

namespace FastPaxos
open Refinement Cslib Relator Relation

variable {A V B : Nat}

/-- A ballot has a bit for each vote, each promise and each value, and one for whether it was opened. -/
def width (A V : Nat) : Nat := 2 * A + V + 1

def ballot : Fact A V B → Fin B
  | .opened b | .promised _ b | .proposed b _ | .voted _ b => b
def spot : Fact A V B → Nat
  | .voted a _ => a
  | .promised a _ => A + a
  | .proposed _ v => 2 * A + v
  | .opened _ => 2 * A + V
def place (f : Fact A V B) : Nat := width A V * ballot f + spot f

theorem spot_lt (f : Fact A V B) : spot f < width A V := by cases f <;> simp only [spot, width] <;> omega

theorem place_lt (f : Fact A V B) : place f < width A V * B :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (spot_lt f) _) (Nat.mul_succ .. ▸ Nat.mul_le_mul_left _ (ballot f).isLt)

theorem place_inj (f g : Fact A V B) (h : place f = place g) : f = g := by
  have q (f : Fact A V B) : place f / width A V = ballot f := by
    rw [place, Nat.mul_add_div (show 0 < width A V from Nat.succ_pos _), Nat.div_eq_of_lt (spot_lt f), Nat.add_zero]
  have hb : ballot f = ballot g := Fin.ext (by rw [← q, ← q, h])
  have hs : spot f = spot g := by simpa [place, hb] using h
  cases f <;> cases g <;> simp only [ballot, spot] at hb hs <;> subst hb <;> first | rfl | (congr 1; omega) | (exfalso; omega)

/-- A stored state has a number, whose bits are the facts. -/
def Stored {τ : Type} (val : τ → Nat) (t : τ) (F : Set (Fact A V B)) : Prop := BitSet place (val t) F

/-- **A stored state stands for a state of Paxos**, by both ideas. -/
def Packed {τ : Type} (val : τ → Nat) : τ → State (Fin A) (Fin V) (Fin B) → Prop := Comp (Stored val) (flip Tells)

/-- **What a program has to do:** make each step that adds a fact, and tell the good states. Then its answer is right about Paxos.
`val` reads a stored state as a number, and gives each number once. -/
theorem answer_of {τ : Type} [Flat τ] {val : τ → Nat} (inj : ∀ t u, val t = val u → t = u) (all : ∀ n < 2 ^ (width A V * B), ∃ t, val t = n) {P : Program τ} (start : val P.start = 0)
    (next : ∀ (F : Set (Fact A V B)) t, Stored val t F → ∀ u, u ∈ P.next t ↔ ∃ μ, μ.fact ∉ F ∧ Can F μ ∧ val u = val t ||| 2 ^ place μ.fact)
    (safe : (Stored val ⇒ Iff) P.Good (Safe (A := A) (V := V) (B := B))) {r : Nat × Bool} (h : Verdict P.Reachable P.Good r) :
    Verdict ((paxos Majority).CanReach (init (Fin A) (Fin V) (Fin B))) (Consistent Majority) r := by
  have one : BiUnique (Packed (A := A) (V := V) (B := B) val) :=
    BiUnique.comp (have h := BitSet.biUnique place_inj; ⟨fun _ _ _ h' h'' => inj _ _ (h.1 h' h''), fun _ _ _ h' h'' => h.2 h' h''⟩) (.flip Tells.biUnique)
  have bits : (Stored val ⇒ Set.Rel (Stored val)) (ReflGen P.Next) (ReflGen (facts A V B).UnlabelledTr) := fun t F h => by
    constructor
    · rintro u (_ | hu)
      · exact ⟨F, .refl, h⟩
      · obtain ⟨μ, _, hc, e⟩ := (next F t h u).mp hu; exact ⟨_, .single ⟨μ, hc, rfl⟩, by rw [Stored, e]; exact BitSet.insert rfl h⟩
    · rintro _ (_ | ⟨μ, hc, rfl⟩)
      · exact ⟨t, .refl, h⟩
      · have h' := BitSet.insert (rfl : μ.fact = μ.fact) h
        by_cases hf : μ.fact ∈ F
        · exact ⟨t, .refl, (Set.ext fun g => ⟨.inr, fun hg => hg.elim (· ▸ hf) id⟩ : F = insert μ.fact F) ▸ h⟩
        · obtain ⟨u, hu⟩ := all _ (h'.lt place_lt); exact ⟨u, .single ((next F t h u).mpr ⟨μ, hf, hc, hu⟩), by rw [Stored, hu]; exact h'⟩
  have steps : (Packed val ⇒ Set.Rel (Packed val)) (ReflGen P.Next) (ReflGen (paxos Majority).UnlabelledTr) := LiftFun.comp_rel bits (rel_reflGen (rel_unlabelledTr facts_same.symm))
  exact LTS.reflTransGen_unlabelledTr ▸ .refine one steps ⟨∅, fun i => by simp [start], facts_start⟩ (fun _ _ ⟨_, hF, hs⟩ => (safe hF).trans hs.safe.symm) h

end FastPaxos
