import Veil
import Refine

/-! # From Veil's own transition system to a verdict about packed states

`#gen_spec` defines a model's transition system, `relationalTransitionSystem`. If a relation between its states and ours goes along with the steps, then a verdict about ours is one about Veil's. -/

namespace Veil.RelationalTransitionSystem
variable {ρ σ l τ : Type}

open _root_.Refinement _root_.Refinement.Relator _root_.Refinement.Relation

/-- `r` is the number of reachable states, and whether `inv` holds in all of them. -/
def Answer (sys : RelationalTransitionSystem ρ σ l) (th : ρ) (inv : σ → Prop) (r : Nat × Bool) : Prop := Verdict (sys.reachable th) inv r

/-- **A verdict about any packed states is one about Veil's system,** if related states take related steps. -/
theorem answer_of_steps {sys : RelationalTransitionSystem ρ σ l} {th : ρ} {inv : σ → Prop} {next : τ → τ → Prop} {t₀ : τ} {Good : Set τ} {R : τ → σ → Prop} (one : BiUnique R)
    (steps : (R ⇒ Set.Rel R) (ReflGen next) (ReflGen (sys.next th))) (assumptions : sys.assumptions th) (start : ∃ s, sys.init th s) (init : ∀ s, sys.init th s → R t₀ s)
    (good : (R ⇒ Iff) Good inv) {r : Nat × Bool} (h : Verdict (ReflTransGen next t₀) Good r) : sys.Answer th inv r := by
  obtain ⟨s₀, h₀⟩ := start
  have e : ReflTransGen (sys.next th) s₀ = sys.reachable th := funext fun s => propext <| by
    constructor
    · intro h; induction h with
      | refl => exact .init _ assumptions h₀
      | tail _ ht ih => exact .step _ _ ih ht
    · intro h; induction h with
      | init s _ h => exact one.2 (init _ h) (init _ h₀) ▸ .refl
      | step _ _ _ ht ih => exact .tail ih ht
  show Verdict (sys.reachable th) inv r
  exact e ▸ h.refine one steps (init _ h₀) good

end Veil.RelationalTransitionSystem
