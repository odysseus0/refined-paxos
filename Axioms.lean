import Paxos

/-! The theorem rests on Lean's three standard axioms, and on nothing left open. -/

/-- info: 'FastPaxos.check_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FastPaxos.check_correct
