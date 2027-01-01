module

public import Bits.Word

@[expose] public section

/-! # Questions about all slots of a word at once

A word can hold `n` small values side by side, in slots of `s` bits. This file answers questions such as "which slots hold a 3?" with a few operations on
the whole word. The answer is a word of marks: bit `i * s` says whether the statement holds for slot `i`, and all other bits are 0 (`Marks`).

Marks compose. "And", "or" and "not" are operations on words, "is there one?" asks whether the word is 0, and a set with one bit for each element is a word of
marks already (`s = 1`). So a question is put together from the rules below, and its proof from their proofs. -/

namespace Bits

/-- `m` marks the slots, among the first `n`, for which `P` holds. -/
structure Marks (n s : Nat) (P : Nat → Prop) (m : UInt64) : Prop where
  testBit : ∀ j, m.toNat.testBit j = true ↔ ∃ i, i < n ∧ j = i * s ∧ P i

variable {n s : Nat} {P Q : Nat → Prop} {m k x y : UInt64}

/-! ## Combining marks -/

namespace Marks

theorem congr (h : Marks n s P m) (e : ∀ i < n, P i ↔ Q i) : Marks n s Q m :=
  ⟨fun j => (h.testBit j).trans ⟨fun ⟨i, a, b, c⟩ => ⟨i, a, b, (e i a).mp c⟩, fun ⟨i, a, b, c⟩ => ⟨i, a, b, (e i a).mpr c⟩⟩⟩

theorem mem (h : Marks n s P m) (hs : 0 < s) {i : Nat} (hi : i < n) : m.toNat.testBit (i * s) = true ↔ P i := by
  rw [h.testBit]
  constructor
  · rintro ⟨j, _, e, hj⟩; rwa [Nat.eq_of_mul_eq_mul_right hs e]
  · exact fun hp => ⟨i, hi, rfl, hp⟩

theorem and (hs : 0 < s) (h : Marks n s P m) (h' : Marks n s Q k) : Marks n s (fun i => P i ∧ Q i) (m &&& k) := by
  refine ⟨fun j => ?_⟩
  rw [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true, h.testBit, h'.testBit]
  constructor
  · rintro ⟨⟨i, hi, e, hp⟩, ⟨i', _, e', hq⟩⟩
    obtain rfl := Nat.eq_of_mul_eq_mul_right hs (e ▸ e')
    exact ⟨i, hi, e, hp, hq⟩
  · rintro ⟨i, hi, e, hp, hq⟩; exact ⟨⟨i, hi, e, hp⟩, ⟨i, hi, e, hq⟩⟩

theorem or (h : Marks n s P m) (h' : Marks n s Q k) : Marks n s (fun i => P i ∨ Q i) (m ||| k) := by
  refine ⟨fun j => ?_⟩
  rw [UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_true, h.testBit, h'.testBit]
  constructor
  · rintro (⟨i, hi, e, hp⟩ | ⟨i, hi, e, hq⟩)
    · exact ⟨i, hi, e, .inl hp⟩
    · exact ⟨i, hi, e, .inr hq⟩
  · rintro ⟨i, hi, e, hp | hq⟩
    · exact .inl ⟨i, hi, e, hp⟩
    · exact .inr ⟨i, hi, e, hq⟩

/-- `P` and not `Q`. -/
theorem diff (hs : 0 < s) (h : Marks n s P m) (h' : Marks n s Q k) : Marks n s (fun i => P i ∧ ¬ Q i) (m &&& ~~~k) := by
  refine ⟨fun j => ?_⟩
  rw [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true, h.testBit]
  constructor
  · rintro ⟨⟨i, hi, e, hp⟩, hq⟩
    refine ⟨i, hi, e, hp, fun q => ?_⟩
    have hj : j < 64 := Decidable.byContradiction fun c => by rw [testBit_of_lt (~~~k).toNat_lt (by omega)] at hq; cases hq
    rw [testBit_not hj, (h'.testBit j).mpr ⟨i, hi, e, q⟩] at hq
    cases hq
  · rintro ⟨i, hi, e, hp, hq⟩
    refine ⟨⟨i, hi, e, hp⟩, ?_⟩
    have hj : j < 64 := Decidable.byContradiction fun c => by
      have := (h.testBit j).mpr ⟨i, hi, e, hp⟩
      rw [testBit_of_lt m.toNat_lt (by omega)] at this; cases this
    rw [testBit_not hj, Bool.not_eq_true', Bool.eq_false_iff]
    intro c
    obtain ⟨i', _, e', q⟩ := (h'.testBit j).mp c
    obtain rfl := Nat.eq_of_mul_eq_mul_right hs (e ▸ e')
    exact hq q

/-- "Is there one?" -/
theorem ne_zero (h : Marks n s P m) : m ≠ 0 ↔ ∃ i, i < n ∧ P i := by
  constructor
  · intro hm
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero fun e => hm (UInt64.toNat_inj.mp (e : m.toNat = (0 : UInt64).toNat))
    obtain ⟨i, hi, _, hp⟩ := (h.testBit j).mp hj
    exact ⟨i, hi, hp⟩
  · rintro ⟨i, hi, hp⟩ rfl
    have := (h.testBit (i * s)).mpr ⟨i, hi, rfl, hp⟩
    simp at this

theorem eq_zero (h : Marks n s P m) : m = 0 ↔ ∀ i < n, ¬ P i := by
  constructor
  · intro e i hi hp; exact h.ne_zero.mpr ⟨i, hi, hp⟩ e
  · intro c; exact Decidable.byContradiction fun e => let ⟨i, hi, hp⟩ := h.ne_zero.mp e; c i hi hp

end Marks

/-! ## Counting -/

/-- The lowest bit that is set, and what `m &&& (m - 1)` does: it clears this bit. -/
theorem clear_lowest (hm : m ≠ 0) : ∃ b, m.toNat.testBit b = true ∧ (∀ j < b, m.toNat.testBit j = false) ∧
    ∀ j, (m &&& (m - 1)).toNat.testBit j = (m.toNat.testBit j && decide (j ≠ b)) := by
  have split : ∀ x : Nat, x ≠ 0 → ∃ b q, x = 2 ^ b * (2 * q + 1) := by
    intro x
    induction x using Nat.strongRecOn with
    | _ x ih =>
      intro hx
      rcases Nat.mod_two_eq_zero_or_one x with e | e
      · obtain ⟨b, q, h⟩ := ih (x / 2) (by omega) (by omega)
        exact ⟨b + 1, q, by rw [Nat.pow_succ', Nat.mul_assoc, ← h]; omega⟩
      · exact ⟨0, x / 2, by omega⟩
  obtain ⟨b, q, e⟩ := split m.toNat fun e => hm (UInt64.toNat_inj.mp e)
  have p := Nat.two_pow_pos b
  have e1 : (m - 1).toNat = 2 ^ (b + 1) * q + (2 ^ b - 1) := by
    have : 1 ≤ m.toNat := by rw [e]; exact Nat.mul_pos p (by omega)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rwa [UInt64.toNat_one])), e, UInt64.toNat_one, Nat.mul_add, Nat.pow_succ, Nat.mul_assoc]; omega
  have e2 : m.toNat = 2 ^ (b + 1) * q + 2 ^ b := by rw [e, Nat.mul_add, Nat.pow_succ, Nat.mul_assoc]; omega
  have l1 : 2 ^ b - 1 < 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
  have l2 : 2 ^ b < 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
  have t1 : ∀ j, m.toNat.testBit j = if j < b + 1 then decide (b = j) else q.testBit (j - (b + 1)) := fun j => by
    rw [e2, Nat.testBit_two_pow_mul_add _ l2, Nat.testBit_two_pow]
  have t2 : ∀ j, (m - 1).toNat.testBit j = if j < b + 1 then decide (j < b) else q.testBit (j - (b + 1)) := fun j => by
    rw [e1, Nat.testBit_two_pow_mul_add _ l1, Nat.testBit_two_pow_sub_one]
  refine ⟨b, by simp [t1], fun j hj => by rw [t1, ite_eq_left (by omega)]; simp; omega, fun j => ?_⟩
  rw [UInt64.toNat_and, Nat.testBit_and, t1, t2]
  split
  · by_cases c : b = j
    · simp [c]
    · simp [c]
  · simp [show j ≠ b by omega]

/-- The number of bits that are set. One step for each. -/
def countBits (m acc : UInt64) : UInt64 := if m = 0 then acc else countBits (m &&& (m - 1)) (acc + 1)
termination_by m.toNat
decreasing_by
  rename_i h
  have h0 : m.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_and]
  have := Nat.and_le_right (n := m.toNat) (m := (m - 1).toNat)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_one]; omega)), UInt64.toNat_one] at this ⊢
  omega

/-- How many slots are marked. -/
theorem Marks.count (hs : 0 < s) (h : n * s ≤ 64) [DecidablePred P] (hm : Marks n s P m) :
    (countBits m 0).toNat = (List.range n).countP fun i => decide (P i) := by
  have hn : n ≤ 64 := Nat.le_trans (Nat.le_mul_of_pos_right n hs) h
  have key : ∀ (k : Nat) (P : Nat → Prop) [DecidablePred P] (m acc : UInt64), Marks n s P m →
      (List.range n).countP (fun i => decide (P i)) = k → acc.toNat + k ≤ 64 → (countBits m acc).toNat = acc.toNat + k := by
    intro k
    induction k with
    | zero =>
      intro P _ m acc hm hk _
      rw [countBits, ite_eq_left (hm.eq_zero.mpr fun i hi => by
        have := List.countP_eq_zero.mp hk i (List.mem_range.mpr hi); simpa using this)]; rfl
    | succ k ih =>
      intro P _ m acc hm hk ha
      have h0 : m ≠ 0 := hm.ne_zero.mpr (by
        obtain ⟨i, hi, hp⟩ := List.countP_pos_iff.mp (show 0 < (List.range n).countP (fun i => decide (P i)) by omega)
        exact ⟨i, List.mem_range.mp hi, by simpa using hp⟩)
      obtain ⟨b, h1, _, h3⟩ := clear_lowest h0
      obtain ⟨i₀, hi₀, rfl, hp₀⟩ := (hm.testBit b).mp h1
      have hm' : Marks n s (fun i => P i ∧ i ≠ i₀) (m &&& (m - 1)) := ⟨fun j => by
        rw [h3, Bool.and_eq_true, hm.testBit, decide_eq_true_iff]
        constructor
        · rintro ⟨⟨i, hi, rfl, hp⟩, hne⟩; exact ⟨i, hi, rfl, hp, fun e => hne (by rw [e])⟩
        · rintro ⟨i, hi, rfl, hp, hne⟩
          exact ⟨⟨i, hi, rfl, hp⟩, fun e => hne (Nat.eq_of_mul_eq_mul_right hs e)⟩⟩
      have hc : (List.range n).countP (fun i => decide (P i ∧ i ≠ i₀)) = k := by
        have one : (List.range n).countP (fun i => decide (i = i₀)) = 1 := by
          have := List.nodup_range.count_of_mem (List.mem_range.mpr hi₀)
          rw [List.count] at this
          rw [← this]
          exact List.countP_congr fun i _ => by simp
        have add : ∀ l : List Nat, l.countP (fun i => decide (P i)) =
            l.countP (fun i => decide (P i ∧ i ≠ i₀)) + l.countP (fun i => decide (i = i₀)) := by
          intro l
          induction l with
          | nil => rfl
          | cons a l ihl =>
            simp only [List.countP_cons, ihl]
            by_cases c : a = i₀
            · subst c; simp [hp₀]; omega
            · by_cases d : P a <;> simp [c, d]; omega
        have := add (List.range n)
        omega
      have ea : (acc + 1).toNat = acc.toNat + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      rw [countBits, ite_eq_right h0, ih _ _ (acc + 1) hm' hc (by omega), ea]; omega
  have hle : (List.range n).countP (fun i => decide (P i)) ≤ 64 := by
    have := List.countP_le_length (l := List.range n) (p := fun i => decide (P i)); rw [List.length_range] at this; omega
  rw [key _ P m 0 hm rfl (by simpa using hle)]; simp

end Bits
