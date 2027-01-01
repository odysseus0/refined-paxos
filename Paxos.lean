import Paxos.Word

/-! # Paxos, checked for every number of acceptors, values and ballots

`check` counts the states that Paxos can reach, and says whether at most one value is chosen in all of them. `check_correct` says that the answer is right, for the protocol as [`Paxos/Protocol.lean`](Paxos/Protocol.lean) states it. -/

namespace FastPaxos
open Refinement Cslib Relation

/-! ## Sizes that don't fit in one word: the same steps, one fact at a time -/

variable {A V B : Nat}

/-- The facts whose bits are set in `n`. -/
def Has (n : Nat) : Set (Fact A V B) := fun f => n.testBit (place f) = true

section
variable {F : Set (Fact A V B)} [i : DecidablePred F]

instance {f} : Decidable (f ∈ F) := i f
instance {n : Nat} : DecidablePred (Has n : Set (Fact A V B)) := fun f => inferInstanceAs (Decidable (n.testBit (place f) = true))
instance {n : Nat} {P : Fin n → Prop} [DecidablePred P] : Decidable (Majority P) :=
  decidable_of_iff (n < 2 * (List.finRange n).countP (P ·)) (iff_of_eq (by unfold Majority; congr; funext; exact decide_eq_decide.mpr .rfl))
instance {a} {n : Nat} : Decidable (Idle F a n) := inferInstanceAs (Decidable (∀ _, _ → _))
instance {b} {n : Nat} : DecidablePred (Free F b n) := fun _ => inferInstanceAs (Decidable (_ ∧ ∀ _, _ → _))
instance : ∀ μ, Decidable (Can F μ)
  | .prepare _ => .isTrue trivial
  | .promise _ _ | .accept _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .propose _ _ => inferInstanceAs (Decidable ((∀ _, _) ∧ (_ ∨ ∃ _, _)))
instance : Decidable (Safe F) := inferInstanceAs (Decidable (∀ _ _, _))

def actions (A V B : Nat) : List (Action (Fin A) (Fin V) (Fin B)) := (List.finRange B).flatMap fun b =>
  .prepare b :: ((List.finRange A).map (.promise · b) ++ (List.finRange V).flatMap fun v => .propose b v :: (List.finRange A).map (.accept · b v))
end

def big (A V B k : Nat) : Program (Big k) where
  start := ⟨0, Nat.two_pow_pos _⟩
  next t := .over (actions A V B) fun μ => .when (decide (μ.fact ∉ (Has t.val : Set _) ∧ Can (Has t.val) μ)) <|
    if h : t.val ||| 2 ^ place μ.fact < 2 ^ (64 * (k + 1)) then .one ⟨_, h⟩ else .none
  safe t := decide (Safe (Has t.val : Set (Fact A V B)))

theorem big_right {A V B k : Nat} (hk : width A V * B ≤ 64 * (k + 1)) {r} :
    Verdict (big A V B k).Reachable (big A V B k).Good r → Verdict ((paxos Majority).CanReach (init (Fin A) (Fin V) (Fin B))) (Consistent Majority) r := by
  refine answer_of (val := (·.val)) (fun _ _ => Big.ext) (fun n h => ⟨⟨n, Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hk)⟩, rfl⟩) rfl (fun F t h u => ?_) fun t F h => ?_
  all_goals have has : Has _ = F := BitSet.eq place_inj h
  · have all (μ : Action (Fin A) (Fin V) (Fin B)) : μ ∈ actions A V B := by cases μ <;> simp [actions]
    simp only [big, Yield.mem_over, Yield.mem_when, decide_eq_true_eq, all, true_and, has, and_assoc]
    refine exists_congr fun μ => and_congr_right fun _ => and_congr_right fun _ => ?_
    split
    · exact Yield.mem_one.trans ⟨fun e => by rw [e], fun e => Big.ext e⟩
    · next hn => exact ⟨fun h => by simp at h, fun e => absurd (e ▸ u.lt) hn⟩
  · exact decide_eq_true_iff.trans (has ▸ Iff.rfl)

/-! ## The answer -/

/-- Up to this many bits a state is a place in a bitmap (16 MB). -/
def small : Nat := 27

def check (A V B : Nat) : Nat × Bool :=
  let n := width A V * B
  if n ≤ 64 then
    let P := word A.toUInt64 V.toUInt64 B.toUInt64 (width A V).toUInt64
    match if n ≤ small then P.sweep (1 <<< n.toUInt64) else none with
    | some r => r
    | none => P.bfs
  else (big A V B (n / 64)).bfs

/-- **`check` is right about Paxos**, for every number of acceptors, values and ballots: it returns how many states can be reached, and whether at most one value is chosen in all of them. -/
theorem check_correct (A V B : Nat) :
    let reachable := {s | (paxos Majority).CanReach (init (Fin A) (Fin V) (Fin B)) s}
    reachable.Finite ∧ reachable.ncard = (check A V B).1 ∧ ((check A V B).2 = true ↔ ∀ s ∈ reachable, Consistent Majority s) := by
  show Verdict ((paxos Majority).CanReach (init (Fin A) (Fin V) (Fin B))) (Consistent Majority) (check A V B)
  unfold check
  simp only
  split
  · next h =>
    refine word_right h ?_
    split
    · next hr => exact Program.sweep_verdict (Option.ite_none_right_eq_some.mp hr).2
    · exact Program.bfs_verdict
  · exact big_right (by omega) Program.bfs_verdict

end FastPaxos
