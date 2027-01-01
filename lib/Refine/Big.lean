module

public import Flat.Class
import Init.Data.Nat.Lemmas

@[expose] public section

/-! # States of as many words as the size needs

If the size of a model is a variable, so is the number of words that a state needs. `Big k` is a number that is stored as `k + 1` words, for any `k`. A program computes with the plain number `val`, which is slower than a
`UInt64`, and `Program.bfs` stores the words. Where the size fits in one word, use a program on `UInt64` instead. [`example/Paxos.lean`](../../Paxos.lean) has both. -/

/-- A number below `2 ^ (64 * (k + 1))`, stored as `k + 1` words. -/
structure Big (k : Nat) where
  val : Nat
  lt : val < 2 ^ (64 * (k + 1))

namespace Big

theorem ext {k : Nat} : ∀ {x y : Big k}, x.val = y.val → x = y | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- The number with the words `f 0, …, f (n - 1)`. -/
def ofWords : (n : Nat) → ((i : Nat) → i < n → UInt64) → Nat
  | 0, _ => 0
  | n + 1, f => ofWords n (fun i h => f i (Nat.lt_succ_of_lt h)) ||| (f n (Nat.lt_succ_self n)).toNat <<< (64 * n)

theorem testBit_ofWords {i : Nat} : ∀ {n : Nat} {f : (i : Nat) → i < n → UInt64}, (ofWords n f).testBit i = if h : i / 64 < n then (f (i / 64) h).toNat.testBit (i % 64) else false
  | 0, _ => by simp [ofWords]
  | n + 1, f => by
    rw [ofWords, Nat.testBit_or, testBit_ofWords, Nat.testBit_shiftLeft]
    by_cases h : i / 64 = n
    · subst h
      simp [show 64 * (i / 64) ≤ i by omega, show i - 64 * (i / 64) = i % 64 by omega]
    · by_cases h' : i / 64 < n
      · simp [h', show i / 64 < n + 1 by omega, show ¬ 64 * n ≤ i by omega]
      · have : (f n (Nat.lt_succ_self n)).toNat.testBit (i - 64 * n) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f n _).toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [h', show ¬ i / 64 < n + 1 by omega, this]

theorem ofWords_lt {n : Nat} {f : (i : Nat) → i < n → UInt64} : ofWords n f < 2 ^ (64 * n) :=
  Nat.lt_pow_two_of_testBit _ fun i h => by rw [testBit_ofWords, dite_eq_right (by omega)]

instance {k : Nat} : Flat (Big k) where
  words := k + 1
  words_pos := k.succ_pos
  word x i _ := (x.val >>> (64 * i)).toUInt64
  ofWords f := ⟨ofWords (k + 1) f, ofWords_lt⟩
  loop f b := Nat.fold (k + 1) f b
  ofWords_word x := ext <| Nat.eq_of_testBit_eq fun i => by
    rw [testBit_ofWords]
    split
    · simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show i % 64 < 64 by omega, show 64 * (i / 64) + i % 64 = i by omega, -Nat.reducePow]
    · exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.lt (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  loop_eq _ _ := rfl

end Big
