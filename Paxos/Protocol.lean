import Refine

/-! # Paxos

This is Lamport's `Paxos.tla`, the one in "How to win a Turing award", written as a transition system of CSLib. It doesn't say how to store anything. His quorums are any sets that overlap, and [the page](../README.md) takes majorities. -/

namespace FastPaxos
open Refinement Cslib

variable (Acceptor Value Ballot : Type)

/-! ## The state -/

inductive Message
  | prepare  (b : Ballot)
  /-- `a` won't act in a ballot below `b` any more. `last` is its last vote so far. -/
  | promise  (a : Acceptor) (b : Ballot) (last : Option (Ballot × Value))
  | propose  (b : Ballot) (v : Value)
  | accepted (a : Acceptor) (b : Ballot) (v : Value)

structure State where
  /-- everything sent so far -/
  msgs : Set (Message Acceptor Value Ballot)
  /-- the highest ballot in which an acceptor has acted -/
  maxBal : Acceptor → Option Ballot
  /-- its last vote -/
  vote : Acceptor → Option (Ballot × Value)

def init : State Acceptor Value Ballot where
  msgs := ∅
  maxBal _ := none
  vote _ := none

/-! ## The steps -/

/-- The names of the steps. -/
inductive Action
  | prepare (b : Ballot)
  | promise (a : Acceptor) (b : Ballot)
  | propose (b : Ballot) (v : Value)
  | accept  (a : Acceptor) (b : Ballot) (v : Value)

variable {Acceptor Value Ballot}
variable [DecidableEq Acceptor] [LT Ballot] [LE Ballot] (Quorum : Set Acceptor → Prop)

def set {α : Type} (f : Acceptor → α) (a : Acceptor) (x : α) : Acceptor → α := fun a' => if a' = a then x else f a'

/-- In its promise for ballot `b`, a member of `Q` reports a vote for `v` in ballot `c`. -/
def Reported (s : State Acceptor Value Ballot) (Q : Set Acceptor) (b c : Ballot) (v : Value) : Prop :=
  ∃ a ∈ Q, .promise a b (some (c, v)) ∈ s.msgs

/-- Above each result, what has to hold for the step. -/
inductive Step (s : State Acceptor Value Ballot) : Action Acceptor Value Ballot → State Acceptor Value Ballot → Prop
  /-- Phase 1a: a leader opens ballot `b`. -/
  | prepare (b) :
      Step s (.prepare b) { s with msgs := insert (.prepare b) s.msgs }
  /-- Phase 1b: an acceptor answers a ballot above all in which it has acted, and reports its last vote. -/
  | promise (a b) :
      .prepare b ∈ s.msgs →
      (∀ c ∈ s.maxBal a, c < b) →
      Step s (.promise a b) { s with msgs := insert (.promise a b (s.vote a)) s.msgs, maxBal := set s.maxBal a (some b) }
  /-- Phase 2a: once a quorum has answered, the leader proposes one value: that of the highest vote reported, or any if there is none. -/
  | propose (b v Q) :
      (∀ w, .propose b w ∉ s.msgs) →
      Quorum Q →
      (∀ a ∈ Q, ∃ last, .promise a b last ∈ s.msgs) →
      ((∀ c w, ¬ Reported s Q b c w) ∨ ∃ c, Reported s Q b c v ∧ ∀ c' w, Reported s Q b c' w → c' ≤ c) →
      Step s (.propose b v) { s with msgs := insert (.propose b v) s.msgs }
  /-- Phase 2b: an acceptor votes for the proposal, unless it has acted in a higher ballot. -/
  | accept (a b v) :
      .propose b v ∈ s.msgs →
      (∀ c ∈ s.maxBal a, c ≤ b) →
      Step s (.accept a b v) { msgs := insert (.accepted a b v) s.msgs, maxBal := set s.maxBal a (some b), vote := set s.vote a (some (b, v)) }

def paxos : LTS (State Acceptor Value Ballot) (Action Acceptor Value Ballot) := ⟨Step Quorum⟩

/-! ## What has to hold -/

/-- A quorum has voted for `v` in one ballot. -/
def Chosen (s : State Acceptor Value Ballot) (v : Value) : Prop :=
  ∃ b Q, Quorum Q ∧ ∀ a ∈ Q, .accepted a b v ∈ s.msgs

/-- At most one value is chosen. -/
def Consistent (s : State Acceptor Value Ballot) : Prop :=
  ∀ v w, Chosen Quorum s v → Chosen Quorum s w → v = w

open Classical in
/-- The quorums of the examples: more than half of `n` acceptors. -/
def Majority {n : Nat} (Q : Set (Fin n)) : Prop := n < 2 * (List.finRange n).countP (· ∈ Q)

end FastPaxos
