# Our copies of Mathlib's and CSLib's definitions say the same as the originals

Theorems of [`Refine`](../README.md#the-library) are stated in the words of Mathlib and CSLib: `ReflTransGen`, `LTS`, `IsBisimulation`, `Set.ncard` and so on. The library depends on neither, so it has copies, in [`Refine/Standard.lean`](../lib/Refine/Standard.lean). Here both are side by side, and [`Compare.lean`](Compare.lean) proves for each that the copy means what the original means.

| | How it is proved |
|---|---|
| `LiftFun`, `BiUnique`, `Comp`, `IsSimulation`, `IsBisimulation` and others | `rfl`: the same definition |
| `ReflTransGen`, `ReflGen`, `Forall₂`, `MTr`, `CanReach` | The same rules, and a short induction |
| **`Set`** | Written another way. Mathlib now has a structure around a predicate, and the copy is the predicate. `Compare.set` goes from one to the other, one to one, and each word on sets means the same |
| **`Finite`, `ncard`** | Written another way. Here a set is finite if a list has its members, and `ncard` is the length of such a list without repeats. In Mathlib it is about finite types and cardinal numbers. `finite` and `ncard` prove them equal, also for infinite sets, where both say 0 |

Nothing depends on this package, and the tests don't build it, because it downloads much of Mathlib. Build it again when `Standard.lean` changes, or to compare with a newer Mathlib. It was last built on 2027-01-01 with both at v4.36.0.

```sh
export MATHLIB_NO_CACHE_ON_UPDATE=1      # otherwise Lake fetches all of Mathlib, several GB
lake update
lake exe cache get Mathlib.Data.Set.Card Mathlib.Order.FixedPoints Mathlib.SetTheory.Ordinal.FixedPointApproximants Mathlib.Tactic.TFAE Mathlib.Data.Fintype.Order Mathlib.Logic.Relation Mathlib.Data.List.Forall2      # 76 MB
lake build
```
