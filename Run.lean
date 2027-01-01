import Paxos

/-- `paxos A V B`: the number of reachable states with `A` acceptors, `V` values and `B` ballots, and whether at most one value is chosen in each. `check_correct` says what the answer means. -/
def main (args : List String) : IO UInt32 := do
  let some [A, V, B] := args.mapM String.toNat? | IO.eprintln "paxos ACCEPTORS VALUES BALLOTS"; return 2
  let (states, safe) := FastPaxos.check A V B
  IO.println s!"{states} states, {if safe then "at most one value is chosen in each" else "two values are chosen in one of them"}"
  return if safe then 0 else 1
