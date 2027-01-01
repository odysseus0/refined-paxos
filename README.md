# Paxos in Lean, refined from logic to one machine word

This is a model checker for Paxos in pure Lean. With 3 acceptors, 3 values and 4 ballots, Paxos can reach 17,436,705 states. The checker visits all of them in 2.0 s on one core of a MacBook (M4 Max), and keeps each in 8 bytes. A theorem says that its answers are right, at every size, about [a specification](Paxos/Protocol.lean) that says nothing about how to store or compute anything.

```sh
lake build                   # checks the proofs, in about a minute
lake exe paxos 3 3 4         # 3 acceptors, 3 values, 4 ballots
```

The specification is a page of logic, and the program is a page of bit operations. What connects them is **refinement**: three small steps down, each with one idea and a proof of its own.

| | What a state is |
|---|---|
| [Specification](Paxos/Protocol.lean) | All messages sent, and for each acceptor its highest ballot and its last vote |
| [1. Facts](Paxos/Facts.lean) | The set of things that have happened |
| [2. Bits](Paxos/Bit.lean) | One number, with a bit for each thing that can happen |
| [3. Word](Paxos/Word.lean) | One `UInt64`, and each question is asked about all acceptors at once |

## The specification

Acceptors agree on a value by voting, in numbered ballots. A leader opens a ballot with `prepare`. An acceptor that answers with a `promise` stays out of lower ballots from then on, and reports its last vote. Once a majority has promised, the leader may `propose` a value, and the acceptors may `accept` it, which is their vote. A value is *chosen* when a majority has voted for it in one ballot. The checker asks whether two different values can ever be chosen.

The heart of Paxos is which value a leader may propose in ballot `b`. In Lean, with `Q` a majority:

```lean
| propose (b v Q) :
    (∀ w, .propose b w ∉ s.msgs) →
    Quorum Q →
    (∀ a ∈ Q, ∃ last, .promise a b last ∈ s.msgs) →
    ((∀ c w, ¬ Reported s Q b c w) ∨ ∃ c, Reported s Q b c v ∧ ∀ c' w, Reported s Q b c' w → c' ≤ c) →
    Step s (.propose b v) { s with msgs := insert (.propose b v) s.msgs }
```

The last condition says that nobody in `Q` has reported a vote, or that `v` is the value of the highest vote reported.

## One state on its way down

Take 3 acceptors and 3 values. Ballot 1 was opened, acceptors 1 and 2 promised, value 2 was proposed, and acceptor 1 voted for it. Then ballot 2 was opened, and acceptors 1 and 3 promised. In the specification, that is

```
msgs     prepare 1,  promise 1 1 none,  promise 2 1 none,  propose 1 2,  accepted 1 1 2,
         prepare 2,  promise 1 2 (some (1, 2)),  promise 3 2 none
maxBal   2, 1, 2                  the highest ballot of each acceptor
vote     (1, 2), none, none       its last vote, as ballot and value
```

### 1. A state is what has happened

Much of this is said twice. An acceptor's highest ballot is the highest one where it promised or voted. What it voted for is the one proposal of that ballot. What a promise reported is the acceptor's highest vote below that ballot, since after the promise it can't vote there any more. What is left is eight plain facts:

```
opened 1,  promised 1 1,  promised 2 1,  proposed 1 2,  voted 1 1,  opened 2,  promised 1 2,  promised 3 2
```

So there is a second system, `facts`, whose states are sets of facts. A step adds one, or none if it has happened before. `Tells s F` says that the state `s` of Paxos is the one where the facts `F` have happened. The two systems take the same steps, which is a bisimulation in CSLib's sense:

```lean
theorem facts_same : (paxos Majority).IsBisimulation (facts A V B) Tells
```

The search for a majority `Q` goes away here too. To keep the value of ballot 1, a leader needs a majority that promised its ballot and didn't vote after ballot 1. If there is such a majority, then *all* acceptors like that are one too. So it is enough to count them.

### 2. A fact is a bit

Each ballot gets a row of bits, and the rows, one after the other, make one number. This state is 565913, and a step sets one more bit. `Stored n F` says that the bits of `n` are the facts `F`.

```
            votes    promises   value    open        lowest bit first
ballot 1    1 0 0     1 1 0     0 1 0     1
ballot 2    0 0 0     1 0 1     0 0 0     1
```

### 3. Ask about all acceptors at once

Which value may the leader propose in ballot 2? The votes and the promises are neighbouring bits, so a few operations on the word answer it:

```
promised 2, and never voted before        0 0 1     one of three, so it can't propose just any value
promised 2, and no vote after ballot 1    1 0 1     two of three, a majority
… of these, voted in ballot 1             1 0 0     at least one, so the value of ballot 1 may be proposed
value of ballot 1                         0 1 0     value 2
```

`nextWord` does this for all steps and ballots in eight lines. `next_word` proves that it finds all steps that add a fact and no others, for every size up to 64 bits.

### The refinements chain

`Tells` and `Stored` are relations between two kinds of states, and relations compose:

```lean
def Packed val := Comp (Stored val) (flip Tells)      -- a number stands for facts, and these for a state of Paxos
```

So each proof has one concern. The first knows nothing of bits, and the third nothing of messages. Another layout would leave the first as it is. `answer_of`, in [`Bit.lean`](Paxos/Bit.lean), puts them together, and says what is left to prove about a program: that it makes each step that adds a fact, and recognizes the states that are fine.

## What is proved

```lean
theorem check_correct (A V B : Nat) :
    let reachable := {s | (paxos Majority).CanReach (init (Fin A) (Fin V) (Fin B)) s}
    reachable.Finite ∧ reachable.ncard = (check A V B).1 ∧ ((check A V B).2 = true ↔ ∀ s ∈ reachable, Consistent Majority s)
```

`check` returns the number of states that the specification can reach, and whether at most one value is chosen in each. This says that every answer is right. It doesn't say that the answer is always "yes", as a proof of Paxos itself would.

**To believe the theorem,** read [`Protocol.lean`](Paxos/Protocol.lean), the definitions in [`Standard.lean`](lib/Refine/Standard.lean), and the statement above. Lean checks the rest. **To believe a number that the program prints,** you also trust Lean's compiler and runtime, and a load and a store [written in C](lib/Flat/Native.lean), which Lean has itself from 4.38 on.

**Is it Paxos?** The specification has the four steps of Lamport's [`Paxos.tla`](https://github.com/tlaplus/Examples/blob/master/specifications/PaxosHowToWinATuringAward/Paxos.tla), with the same conditions, which you can check by reading. His quorums are any sets that overlap, and here they are majorities. That it has the same states and steps as [the Paxos in Veil's examples](https://github.com/verse-lab/veil/blob/c9e0439e03bba55397980be338b44bcf860fc591/Examples/TLA/Paxos.lean), a model that others wrote, is [proved](veil/VeilPaxos.lean), for every size with at least one acceptor, value and ballot. Only steps that change nothing differ. To check that proof too, run `cd veil && lake build`, which builds Veil first.

## How fast it is

Veil's model of Paxos also has a checker in assembly, whose machine code is proved: [`george/asm-lace`](https://github.com/verse-lab/veil/tree/89458b8d/Benchmarks/AssemblyActions/Paxos/Native), by the authors of Veil. Both visit the same number of states, on one thread:

| 3 acceptors and | States | | This program | The assembly |
|---|---:|---|---:|---:|
| 3 values, 3 ballots | 362,361 | x86-64 server | 0.09 s, 105 MB | 0.93 s, 266 MB |
| | | M4 Max | 0.04 s, 96 MB | 0.60 s, 265 MB |
| 5 values, 3 ballots | 947,129 | x86-64 server | 0.18 s, 131 MB | 2.72 s, 692 MB |
| | | M4 Max | 0.09 s, 120 MB | 1.76 s, 716 MB |
| 3 values, 4 ballots | 17,436,705 | M4 Max | 2.00 s, 0.97 GB | 46.3 s, 15.9 GB |

**The speed comes from the layout.** The assembly keeps each state as the model has it, with its list of messages, in 730 bytes on average at the first size. It spends about two thirds of its time on hashing, comparing and copying them. This program has 8 bytes to handle. We expect the same layout to be at least as fast in assembly.

**What each side gives up.** The layout here was made by hand for this one protocol, and is fast up to 64 bits for a state, which is `(2 * acceptors + values + 1) * ballots`. Above that, `check` uses numbers of several words. It is still right, and about 85 times slower. The assembly has no such limit. Its proof also reaches further down, to the instructions, and trusts a model of the processor and the C program around it.

<details><summary>How this was measured, and how to repeat it</summary>

Medians of whole runs on 2027-01-01, with peak memory, which also counts the empty room in the hash set. They ran in alternating order: 9 on the server, and 3 on the Mac, in a Linux container. The assembly is the commit 89458b8d, of 2026-12-30. On the server we also ran its last check, which ties the finished file to the proof, and it passes. For the Mac's file we didn't run that check. Both check that at most one value is chosen. The assembly also tests the model's second invariant, `TypeOK`, in every state. Here it is proved instead. Testing it here too takes at most a tenth longer.

```sh
time .lake/build/bin/paxos 3 3 3                                                # here, after lake build
python3 Benchmarks/AssemblyActions/Paxos/Native/check.py                        # in Veil at 89458b8d. It builds the program and checks its proofs
time .lake/veil-assembly/paxos-*/X64Full/paxos 3 3 2 400000 1000                # acceptors, values, highest ballot, room for states, MB to reserve
```

Ballots count from 0 there, so 3 ballots are `2`. Our program is compiled with `-march=native`, as `lakefile.toml` says.

</details>

## The library

All 633 lines in [`Paxos.lean`](Paxos.lean) and [`Paxos/`](Paxos) are about Paxos. What is general is in `lib/`: 4,869 lines, and only the definitions and theorems that Paxos uses. It isn't a package to depend on yet.

- **[`Refine`](lib/Refine)**, 1,239 lines, is the refinement: how relations between two systems compose, and how an answer about one becomes an answer about the other (`Verdict.refine`). It has two searches, proved once for any program (`Program.bfs_verdict`, `Program.sweep_verdict`), and sets as bits (`BitSet`).
- **[`Flat`](lib/Flat)**, 3,373 lines, is an array and a hash set that store states without pointers. The hash set is about half of it. Most of the lines are proof that they do what Lean's own do.
- **[`Bits`](lib/Bits)**, 257 lines, is about the bits of a machine word.

You find the facts, choose the layout and write the fast program. The library guesses none of these. If the program is wrong, a proof fails.

## Credits

The protocol is Lamport's. Going down step by step, with relations that compose, is the way of Isabelle's Refinement Framework ([Lammich and Tuerk 2012](https://doi.org/10.1007/978-3-642-32347-8_12), [Lammich 2013](https://doi.org/10.1007/978-3-642-39634-2_9)), and the idea goes back to [Hoare 1972](https://doi.org/10.1007/BF00289507). The words for sets, relations and transition systems are those of Mathlib and [CSLib](https://github.com/leanprover/cslib), copied into [`Standard.lean`](lib/Refine/Standard.lean) so that nothing else has to be built. [`mathlib/`](mathlib/README.md) proves that the copies say the same. Claude wrote most of the Lean.

[MIT license](LICENSE), except for the definitions in `lib/Refine/Standard.lean`, which are under [Apache 2.0](LICENSE-APACHE).
