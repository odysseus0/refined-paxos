module

public import Bits.Word

@[expose] public section

/-! # Questions about all slots of a word at once

A word can hold `n` small values side by side, in slots of `s` bits. This file answers questions such as "which slots hold a 3?" with a few operations on
the whole word. The answer is a word of marks: bit `i * s` says whether the statement holds for slot `i`, and all other bits are 0 (`Marks`).

Marks compose. "And", "or" and "not" are operations on words, "is there one?" asks whether the word is 0, and a set with one bit for each element is a word of
marks already (`s = 1`). So a question is put together from the rules below, and its proof from their proofs. -/

namespace Bits

/-- The number in slot `i`. -/
def slot (x : UInt64) (s i : Nat) : Nat := x.toNat / 2 ^ (i * s) % 2 ^ s

/-- `m` marks the slots, among the first `n`, for which `P` holds. -/
structure Marks (n s : Nat) (P : Nat → Prop) (m : UInt64) : Prop where
  testBit : ∀ j, m.toNat.testBit j = true ↔ ∃ i, i < n ∧ j = i * s ∧ P i

variable {n s : Nat} {P Q : Nat → Prop} {m k x y : UInt64}

theorem slot_lt {i : Nat} : slot x s i < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem testBit_slot {i b : Nat} (h : b < s) : (slot x s i).testBit b = x.toNat.testBit (i * s + b) := by
  rw [slot, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true h, Bool.true_and, Nat.add_comm]

theorem slot_ext {i : Nat} (h : ∀ b < s, x.toNat.testBit (i * s + b) = y.toNat.testBit (i * s + b)) : slot x s i = slot y s i := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < s
  · rw [testBit_slot hb, testBit_slot hb, h b hb]
  · have : 2 ^ s ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le slot_lt this), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le slot_lt this)]

theorem slot_end {i : Nat} (hi : i < n) : i * s + s ≤ n * s := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi

/-! ## Combining marks -/

namespace Marks

/-- Marks are determined by what they stand for. -/
theorem unique (h : Marks n s P m) (h' : Marks n s Q k) (e : ∀ i < n, P i ↔ Q i) : m = k := by
  refine UInt64.toNat_inj.mp (Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.mpr ?_)
  rw [h.testBit, h'.testBit]
  exact ⟨fun ⟨i, a, b, c⟩ => ⟨i, a, b, (e i a).mp c⟩, fun ⟨i, a, b, c⟩ => ⟨i, a, b, (e i a).mpr c⟩⟩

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

/-- One slot. -/
theorem single {i : Nat} (hi : i < n) (h64 : i * s < 64) : Marks n s (· = i) (1 <<< UInt64.ofNat (i * s)) := by
  refine ⟨fun j => ?_⟩
  rw [testBit_shl h64, UInt64.toNat_one]
  simp only [Bool.and_eq_true, decide_eq_true_iff, Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨i, hi, by omega, rfl⟩
  · rintro ⟨_, _, rfl, rfl⟩; omega

end Marks

/-! ## A mark in every slot -/

/-- Bit 0 of each of `n` slots. Written as a quotient, so that the C compiler knows its value. -/
@[inline] def ones (n s : Nat) : UInt64 := low (n * s) / low s

def onesNat (s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => onesNat s n + 2 ^ (n * s)

theorem onesNat_mul (s n : Nat) : onesNat s n * (2 ^ s - 1) + 1 = 2 ^ (n * s) := by
  induction n with
  | zero => simp [onesNat]
  | succ n ih =>
    have h1 := Nat.two_pow_pos s
    have h2 := Nat.two_pow_pos (n * s)
    rw [onesNat, Nat.add_mul, Nat.succ_mul, Nat.pow_add, Nat.mul_sub_one (2 ^ (n * s))]
    have := Nat.le_mul_of_pos_right (2 ^ (n * s)) h1
    omega

theorem onesNat_lt (hs : 0 < s) (n : Nat) : onesNat s n < 2 ^ (n * s) := by
  have h := onesNat_mul s n
  have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  have := Nat.le_mul_of_pos_right (onesNat s n) (show 0 < 2 ^ s - 1 by omega)
  omega

theorem toNat_ones (hs : 0 < s) (h : n * s ≤ 64) : (ones n s).toNat = onesNat s n := by
  cases n with
  | zero => simp [ones, low, onesNat]
  | succ n =>
    have hs' : s ≤ 64 := Nat.le_trans (Nat.le_mul_of_pos_left s (Nat.succ_pos n)) h
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    have := onesNat_mul s (n + 1)
    rw [ones, UInt64.toNat_div, toNat_low h, toNat_low hs', ← this, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel _ (by omega)

theorem marks_ones (hs : 0 < s) (h : n * s ≤ 64) : Marks n s (fun _ => True) (ones n s) := by
  refine ⟨fun j => ?_⟩
  rw [toNat_ones hs h]
  clear h
  induction n with
  | zero => simp [onesNat]
  | succ n ih =>
    rw [onesNat, Nat.add_comm, ← Nat.mul_one (2 ^ (n * s)), Nat.two_pow_add_eq_or_of_lt (onesNat_lt hs n), Nat.testBit_or, Bool.or_eq_true, ih, Nat.mul_one,
      Nat.testBit_two_pow, decide_eq_true_iff]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n, by omega, h.symm, trivial⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h, _⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact .inr ⟨i, hi, h, trivial⟩
      · exact .inl h.symm

/-- "Not" for marks. -/
theorem Marks.not (hs : 0 < s) (h : n * s ≤ 64) (hm : Marks n s P m) : Marks n s (fun i => ¬ P i) (ones n s &&& ~~~m) :=
  ((marks_ones hs h).diff hs hm).congr fun i _ => by simp

/-- "For all" for marks. -/
theorem Marks.eq_ones (hs : 0 < s) (h : n * s ≤ 64) (hm : Marks n s P m) : m = ones n s ↔ ∀ i < n, P i := by
  constructor
  · intro e i hi
    exact (hm.mem hs hi).mp (by rw [e]; exact ((marks_ones hs h).mem hs hi).mpr trivial)
  · exact fun a => hm.unique (marks_ones hs h) fun i hi => iff_true_intro (a i hi)

/-! ## Comparing slots -/

/-- The first bit of a slot is the last one of the marks shifted by `s - 1`. -/
@[inline] def tops (n s : Nat) : UInt64 := ones n s <<< UInt64.ofNat (s - 1)

theorem testBit_tops (hs : 0 < s) (h : n * s ≤ 64) {j : Nat} : (tops n s).toNat.testBit j = true ↔ ∃ i, i < n ∧ j = i * s + (s - 1) := by
  cases n with
  | zero => simp [tops, ones, low]
  | succ n =>
    have hs' : s ≤ 64 := Nat.le_trans (Nat.le_mul_of_pos_left s (Nat.succ_pos n)) h
    rw [tops, testBit_shl (by omega)]
    simp only [Bool.and_eq_true, decide_eq_true_iff, (marks_ones hs h).testBit]
    constructor
    · rintro ⟨⟨_, h1⟩, i, hi, e, _⟩; exact ⟨i, hi, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have := slot_end (s := s) hi
      exact ⟨⟨by omega, by omega⟩, i, hi, by omega, trivial⟩

/-- Marks the slots where `x` holds at least as much as `y`. Each slot is subtracted on its own: the bit that is set in `x` before the subtraction stops a borrow. -/
@[inline] def geSlots (n s : Nat) (x y : UInt64) : UInt64 :=
  let h := tops n s
  let t := (x ||| h) - (y &&& ~~~h)
  (((x &&& ~~~y) ||| (~~~(x ^^^ y) &&& t)) &&& h) >>> UInt64.ofNat (s - 1)

/-- If no slot of `b` holds more than the same slot of `a`, each slot of the difference is the difference of the slots. -/
theorem slot_sub {a b : UInt64} (h : n * s ≤ 64) (hle : ∀ i < n, slot b s i ≤ slot a s i) :
    ∀ i < n, slot (a - b) s i = slot a s i - slot b s i := by
  have hab : ((a - b).toNat + b.toNat) % 2 ^ 64 = a.toNat := by
    rw [← UInt64.toNat_add, UInt64.sub_add_cancel]
  have split : ∀ (z : UInt64) i, z.toNat % 2 ^ ((i + 1) * s) = z.toNat % 2 ^ (i * s) + 2 ^ (i * s) * slot z s i := by
    intro z i
    rw [Nat.succ_mul, Nat.pow_add, Nat.mod_mul]; rfl
  have key : ∀ i ≤ n, (a - b).toNat % 2 ^ (i * s) + b.toNat % 2 ^ (i * s) = a.toNat % 2 ^ (i * s) ∧
      ∀ k < i, slot (a - b) s k = slot a s k - slot b s k := by
    intro i
    induction i with
    | zero => intro _; simp [Nat.mod_one]
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hdvd : 2 ^ ((i + 1) * s) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (Nat.le_trans (Nat.mul_le_mul_right s hi) h)
      have h3 : ((a - b).toNat + b.toNat) % 2 ^ ((i + 1) * s) = a.toNat % 2 ^ ((i + 1) * s) := by
        rw [← Nat.mod_mod_of_dvd _ hdvd, hab]
      have h4 := hle i (by omega)
      have l1 := slot_lt (x := a - b) (s := s) (i := i)
      have l2 := slot_lt (x := a) (s := s) (i := i)
      have m1 : a.toNat % 2 ^ (i * s) < 2 ^ (i * s) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have e : slot (a - b) s i = slot a s i - slot b s i := by
        rw [Nat.add_mod, split, split, split] at h3
        have h5 : (a - b).toNat % 2 ^ (i * s) + 2 ^ (i * s) * slot (a - b) s i + (b.toNat % 2 ^ (i * s) + 2 ^ (i * s) * slot b s i) =
            a.toNat % 2 ^ (i * s) + 2 ^ (i * s) * (slot (a - b) s i + slot b s i) := by rw [Nat.mul_add]; omega
        rw [h5, Nat.succ_mul, Nat.pow_add, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m1,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt m1, Nat.zero_add] at h3
        have h6 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (i * s)) (Nat.add_left_cancel h3)
        by_cases c : slot (a - b) s i + slot b s i < 2 ^ s
        · rw [Nat.mod_eq_of_lt c] at h6; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h6; omega
      refine ⟨?_, fun k hk => ?_⟩
      · rw [split, split, split, e, Nat.mul_sub]
        have := Nat.mul_le_mul_left (2 ^ (i * s)) h4
        omega
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact h2 k hk
        · exact e
  exact fun i hi => (key n (Nat.le_refl _)).2 i hi

/-- A slot, as its last bit and the rest. -/
theorem slot_eq_top {i : Nat} (hs : 0 < s) : slot x s i = 2 ^ (s - 1) * (x.toNat.testBit (i * s + (s - 1))).toNat + slot x s i % 2 ^ (s - 1) := by
  have h : slot x s i / 2 ^ (s - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_succ', show (s - 1).succ = s by omega]; exact slot_lt
  have e : (x.toNat.testBit (i * s + (s - 1))).toNat = slot x s i / 2 ^ (s - 1) := by
    rw [← testBit_slot (by omega), Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt h]
    generalize slot x s i / 2 ^ (s - 1) = q at *
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> rfl
  rw [e]; exact (Nat.div_add_mod _ _).symm

theorem slot_low_congr {i : Nat} (h : ∀ b < s - 1, x.toNat.testBit (i * s + b) = y.toNat.testBit (i * s + b)) (hs : 0 < s) :
    slot x s i % 2 ^ (s - 1) = slot y s i % 2 ^ (s - 1) := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hb : b < s - 1
  · rw [testBit_slot (by omega), testBit_slot (by omega), h b hb]
  · simp [hb]

theorem marks_geSlots (hs : 0 < s) (h : n * s ≤ 64) (x y : UInt64) :
    Marks n s (fun i => slot y s i ≤ slot x s i) (geSlots n s x y) := by
  cases Nat.eq_zero_or_pos n with
  | inl h0 => subst h0; exact ⟨fun j => by simp [geSlots, tops, ones, low]⟩
  | inr hn =>
  have hs' : s ≤ 64 := Nat.le_trans (Nat.le_mul_of_pos_left s hn) h
  have p0 := Nat.two_pow_pos (s - 1)
  -- the bits of the two operands of the subtraction
  have tb : ∀ i < n, ∀ b < s, (tops n s).toNat.testBit (i * s + b) = decide (b = s - 1) := by
    intro i hi b hb
    rw [Bool.eq_iff_iff, testBit_tops hs h, decide_eq_true_iff]
    constructor
    · rintro ⟨i', _, e⟩
      have := congrArg (· % s) e
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show s - 1 < s by omega)] at this
      exact this
    · rintro rfl; exact ⟨i, hi, rfl⟩
  have sa : ∀ i < n, slot (x ||| tops n s) s i = 2 ^ (s - 1) + slot x s i % 2 ^ (s - 1) := by
    intro i hi
    rw [slot_eq_top hs]
    congr 1
    · rw [UInt64.toNat_or, Nat.testBit_or, tb i hi _ (by omega)]; simp
    · refine slot_low_congr (fun b hb => ?_) hs
      rw [UInt64.toNat_or, Nat.testBit_or, tb i hi _ (by omega)]; simp [show b ≠ s - 1 by omega]
  have sb : ∀ i < n, slot (y &&& ~~~tops n s) s i = slot y s i % 2 ^ (s - 1) := by
    intro i hi
    have := slot_end (s := s) hi
    rw [slot_eq_top hs]
    have e1 : (y &&& ~~~tops n s).toNat.testBit (i * s + (s - 1)) = false := by
      rw [UInt64.toNat_and, Nat.testBit_and, testBit_not (by omega), tb i hi _ (by omega)]; simp
    rw [e1, slot_low_congr (y := y) (fun b hb => ?_) hs]
    · simp
    · rw [UInt64.toNat_and, Nat.testBit_and, testBit_not (by omega), tb i hi _ (by omega)]; simp [show b ≠ s - 1 by omega]
  have st := slot_sub h (a := x ||| tops n s) (b := y &&& ~~~tops n s) fun i hi => by
    rw [sa i hi, sb i hi]
    have := Nat.mod_lt (slot y s i) p0
    omega
  refine ⟨fun j => ?_⟩
  unfold geSlots
  dsimp only
  rw [testBit_shr (by omega), UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true, testBit_tops hs h]
  have bit : ∀ i < n, ((((x &&& ~~~y) ||| (~~~(x ^^^ y) &&& ((x ||| tops n s) - (y &&& ~~~tops n s)))).toNat.testBit (i * s + (s - 1))) = true ↔
      slot y s i ≤ slot x s i) := by
    intro i hi
    have hb := slot_end (s := s) hi
    have hx := slot_eq_top (x := x) (i := i) hs
    have hy := slot_eq_top (x := y) (i := i) hs
    have ht := slot_eq_top (x := (x ||| tops n s) - (y &&& ~~~tops n s)) (i := i) hs
    rw [st i hi, sa i hi, sb i hi] at ht
    have lx := Nat.mod_lt (slot x s i) p0
    have ly := Nat.mod_lt (slot y s i) p0
    have lt := Nat.mod_lt (2 ^ (s - 1) + slot x s i % 2 ^ (s - 1) - slot y s i % 2 ^ (s - 1)) p0
    simp only [UInt64.toNat_or, UInt64.toNat_and, Nat.testBit_or, Nat.testBit_and, testBit_not (show i * s + (s - 1) < 64 by omega), UInt64.toNat_xor, Nat.testBit_xor]
    generalize ((x ||| tops n s) - (y &&& ~~~tops n s)).toNat.testBit (i * s + (s - 1)) = c at *
    generalize x.toNat.testBit (i * s + (s - 1)) = a at *
    generalize y.toNat.testBit (i * s + (s - 1)) = b at *
    cases a <;> cases b <;> cases c <;> simp at * <;> omega
  constructor
  · rintro ⟨h1, i, hi, e⟩
    rw [e] at h1
    exact ⟨i, hi, by omega, (bit i hi).mp h1⟩
  · rintro ⟨i, hi, rfl, hp⟩
    rw [Nat.add_comm (s - 1)]
    exact ⟨(bit i hi).mpr hp, i, hi, rfl⟩

/-- Marks the slots where `x` and `y` are equal. -/
@[inline] def eqSlots (n s : Nat) (x y : UInt64) : UInt64 := ones n s &&& ~~~geSlots n s (x ^^^ y) (ones n s)

theorem slot_ones (hs : 0 < s) (h : n * s ≤ 64) {i : Nat} (hi : i < n) : slot (ones n s) s i = 1 := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < s
  · rw [testBit_slot hb, Bool.eq_iff_iff, (marks_ones hs h).testBit, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro ⟨i', _, e, _⟩
      have := congrArg (· % s) e
      simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb] using this
    · rintro rfl; exact ⟨i, hi, rfl, trivial⟩
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le slot_lt (Nat.pow_le_pow_right (by decide) (by omega)))]
    symm; rw [Bool.eq_false_iff, Ne, Nat.testBit_one_eq_true_iff_self_eq_zero]; omega

theorem slot_xor {i : Nat} : slot (x ^^^ y) s i = slot x s i ^^^ slot y s i := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  rw [Nat.testBit_xor]
  by_cases hb : b < s
  · rw [testBit_slot hb, testBit_slot hb, testBit_slot hb, UInt64.toNat_xor, Nat.testBit_xor]
  · have : ∀ z, (slot z s i).testBit b = false := fun z =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le slot_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [this, this, this]; rfl

theorem marks_eqSlots (hs : 0 < s) (h : n * s ≤ 64) (x y : UInt64) :
    Marks n s (fun i => slot x s i = slot y s i) (eqSlots n s x y) :=
  ((marks_geSlots hs h (x ^^^ y) (ones n s)).not hs h).congr fun i hi => by
    rw [slot_ones hs h hi, slot_xor]
    constructor
    · intro c
      have z : slot x s i ^^^ slot y s i = 0 := by omega
      exact Nat.eq_of_testBit_eq fun b => by simpa [Nat.testBit_xor] using congrArg (·.testBit b) z
    · intro e; rw [e, Nat.xor_self]; omega

/-- `c` in each slot. -/
@[inline] def fill (n s : Nat) (c : UInt64) : UInt64 := ones n s * c

theorem slot_fill (hs : 0 < s) (h : n * s ≤ 64) {c : UInt64} (hc : c.toNat < 2 ^ s) {i : Nat} (hi : i < n) : slot (fill n s c) s i = c.toNat := by
  have hn : 0 < n := by omega
  have lt : ∀ n, onesNat s n * c.toNat < 2 ^ (n * s) := by
    intro n
    have h1 := onesNat_mul s n
    have := Nat.mul_le_mul_left (onesNat s n) (show c.toNat ≤ 2 ^ s - 1 by omega)
    omega
  have e : (fill n s c).toNat = onesNat s n * c.toNat := by
    rw [fill, UInt64.toNat_mul, toNat_ones hs h]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lt n) (Nat.pow_le_pow_right (by decide) h))
  rw [slot, e]
  clear h e
  induction n with
  | zero => omega
  | succ n ih =>
    rw [onesNat, Nat.add_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · rw [show n * s = i * s + (s + (n - i - 1) * s) by
          have : n = i + (1 + (n - i - 1)) := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul],
        Nat.pow_add, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.pow_add, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      exact ih hi' (by omega)
    · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (lt i), Nat.zero_add, Nat.mod_eq_of_lt hc]

/-- Marks the slots that hold one of the `codes`. -/
@[inline] def inSlots (n s : Nat) (x : UInt64) (codes : List UInt64) : UInt64 := codes.foldr (fun c m => eqSlots n s x (fill n s c) ||| m) 0

theorem marks_inSlots (hs : 0 < s) (h : n * s ≤ 64) (x : UInt64) {codes : List UInt64} (hc : ∀ c ∈ codes, c.toNat < 2 ^ s) :
    Marks n s (fun i => ∃ c ∈ codes, slot x s i = c.toNat) (inSlots n s x codes) := by
  induction codes with
  | nil => exact ⟨fun j => by simp [inSlots]⟩
  | cons c codes ih =>
    refine ((marks_eqSlots hs h x (fill n s c)).or (ih fun c hc' => hc c (List.mem_cons_of_mem _ hc'))).congr fun i hi => ?_
    rw [slot_fill hs h (hc c List.mem_cons_self) hi]; simp

/-! ## Counting -/

/-- The words of at most `s` bits whose value passes a test. For a fixed test this is a list of constants. -/
def codesOf {α : Type} (s : Nat) (decode : UInt64 → α) (q : α → Prop) [DecidablePred q] : List UInt64 :=
  ((List.range (2 ^ s)).map UInt64.ofNat).filter fun c => q (decode c)

/-- Marks the slots whose value passes any test `q`, with the list of its codes. The way to read a value is an argument, so this is for every way to
store values in slots. -/
theorem marks_codesOf {α : Type} {decode : UInt64 → α} {q : α → Prop} [DecidablePred q] (hs : 0 < s) (h : n * s ≤ 64) (h64 : s < 64) (x : UInt64)
    {codes : List UInt64} (hc : codesOf s decode q = codes) :
    Marks n s (fun i => q (decode (UInt64.ofNat (slot x s i)))) (inSlots n s x codes) := by
  have h2 : 2 ^ s < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h64
  have hmem (c : UInt64) : c ∈ codes ↔ c.toNat < 2 ^ s ∧ q (decode c) := by
    rw [← hc, codesOf, List.mem_filter, List.mem_map, decide_eq_true_iff]
    refine and_congr_left fun _ => ⟨?_, fun h => ⟨c.toNat, List.mem_range.mpr h, UInt64.ofNat_toNat⟩⟩
    rintro ⟨k, hk, rfl⟩
    have hk := List.mem_range.mp hk
    rwa [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
  refine (marks_inSlots hs h x fun c m => ((hmem c).mp m).1).congr fun i _ => ?_
  have hl : slot x s i < 2 ^ s := slot_lt
  have e : (UInt64.ofNat (slot x s i)).toNat = slot x s i := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  constructor
  · rintro ⟨c, m, hcs⟩
    rw [hcs, UInt64.ofNat_toNat]; exact ((hmem c).mp m).2
  · exact fun hq => ⟨_, (hmem _).mpr ⟨by rw [e]; exact hl, hq⟩, e.symm⟩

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
