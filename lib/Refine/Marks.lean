module

public import Refine.Yield
public import Bits

@[expose] public section

/-! # All elements at once

When the parts of the elements are fields of bits, one comparison of whole words finds all elements that a step is for. The answer is a word with one bit for each of them, `Marked w P m`:
bit `i * w` of `m` says if `P i` holds. `and`, `or` and `diff` join questions, `eq_zero` asks if there is one, and `Yield.marked` goes through them.
 -/

/-- Bit `i * w` of `m` says if `P i` holds, and no other bit is set. -/
abbrev Marked {n : Nat} (w : Nat) (P : Fin n → Prop) (m : UInt64) : Prop := Bits.Marks n w (fun i => ∃ h : i < n, P ⟨i, h⟩) m

namespace Marked
variable {n w : Nat} {P Q : Fin n → Prop} {m k : UInt64}

theorem congr (h : Marked w P m) (e : ∀ i, P i ↔ Q i) : Marked w Q m := Bits.Marks.congr h fun _ _ => exists_congr fun _ => e _
theorem and (hw : 0 < w) (h : Marked w P m) (h' : Marked w Q k) : Marked w (fun i => P i ∧ Q i) (m &&& k) :=
  Bits.Marks.congr (Bits.Marks.and hw h h') fun _ hi => by simp [hi]
theorem or (h : Marked w P m) (h' : Marked w Q k) : Marked w (fun i => P i ∨ Q i) (m ||| k) :=
  Bits.Marks.congr (Bits.Marks.or h h') fun _ hi => by simp [hi]
/-- `P` and not `Q`. -/
theorem diff (hw : 0 < w) (h : Marked w P m) (h' : Marked w Q k) : Marked w (fun i => P i ∧ ¬ Q i) (m &&& ~~~k) :=
  Bits.Marks.congr (Bits.Marks.diff hw h h') fun _ hi => by simp [hi]
theorem eq_zero (h : Marked w P m) : m = 0 ↔ ∀ i, ¬ P i := by
  rw [Bits.Marks.eq_zero h]; exact ⟨fun h i hp => h i i.isLt ⟨i.isLt, hp⟩, fun h i hi ⟨_, hp⟩ => h _ hp⟩

end Marked

namespace Yield
variable {τ : Type} [Flat τ]

theorem clear_lowest {m : UInt64} (hm : m ≠ 0) : ∃ b, m ^^^ (m &&& (m - 1)) = 2 ^ b ∧ b < 64 ∧ (m &&& (m - 1)).toNat < m.toNat ∧
    ∀ j, m.toNat.testBit j = true ↔ j = b ∨ (m &&& (m - 1)).toNat.testBit j = true := by
  obtain ⟨b, hb, _, h⟩ := Bits.clear_lowest hm
  have hb64 : b < 64 := Decidable.byContradiction fun c => by rw [Bits.testBit_of_lt m.toNat_lt (by omega)] at hb; cases hb
  have hx : (m ^^^ (m &&& (m - 1))).toNat = 2 ^ b := Nat.eq_of_testBit_eq fun j => by
    rw [UInt64.toNat_xor, Nat.testBit_xor, h, Nat.testBit_two_pow]
    by_cases e : j = b
    · subst e; simp [hb]
    · simp [e, Ne.symm e]
  refine ⟨b, UInt64.toNat_inj.mp ?_, hb64, ?_, fun j => ?_⟩
  · rw [hx, toNat_pow]; exact (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hb64)).symm
  · refine Nat.lt_of_le_of_ne ?_ fun e => ?_
    · rw [UInt64.toNat_and]; exact Nat.and_le_left
    · have := h b; rw [e, hb] at this; simp at this
  · rw [h]; by_cases e : j = b <;> simp [e, hb]

@[specialize] def markedU (g : UInt64 → Yield τ) (m : UInt64) (a : FlatArray τ) : FlatArray τ :=
  if _h : m = 0 then a else
    let m' := m &&& (m - 1)
    markedU g m' ((g (m ^^^ m')).run a)
termination_by m.toNat
decreasing_by obtain ⟨_, _, _, h, _⟩ := clear_lowest _h; exact h

theorem markedU_law {g : UInt64 → Yield τ} {m : UInt64} : ∃ l : List τ, (∀ a, (markedU g m a).toArray = a.toArray ++ l.toArray) ∧ ∀ t, t ∈ l ↔ ∃ j, m.toNat.testBit j = true ∧ t ∈ g (2 ^ j) := by
  induction h : m.toNat using Nat.strongRecOn generalizing m with
  | _ k ih =>
    by_cases h0 : m = 0
    · subst h0
      exact ⟨[], fun a => by unfold markedU; simp, by simp [← h]⟩
    · obtain ⟨b, h1, _, h3, h4⟩ := clear_lowest h0
      obtain ⟨l, hl, hm⟩ := ih _ (h ▸ h3) rfl
      refine ⟨(g (2 ^ b)).toList ++ l, fun a => ?_, fun t => ?_⟩
      · rw [markedU, dite_eq_right h0]; simp only [hl, h1, toArray_run]; simp
      · rw [List.mem_append, hm, ← mem_def]
        simp only [← h, h4]; grind

/-- The values of `g b` for each bit `b` that is set in `m`. -/
@[inline] def marked (m : UInt64) (g : UInt64 → Yield τ) : Yield τ := ⟨markedU g m, let ⟨l, h, _⟩ := markedU_law (g := g) (m := m); law_of l h⟩

theorem mem_marked {n w : Nat} {P : Fin n → Prop} {m : UInt64} (h : Marked w P m) {c : UInt64} (hc : c.toNat = 2 ^ w) {g : UInt64 → Yield τ} {t : τ} :
    t ∈ marked m g ↔ ∃ i : Fin n, P i ∧ t ∈ g (c ^ i.val) := by
  obtain ⟨l, h1, h2⟩ := markedU_law (g := g) (m := m)
  have e : ∀ i, c ^ i = 2 ^ (i * w) := fun i => UInt64.toNat_inj.mp (by
    rw [toNat_pow, toNat_pow, hc, ← Nat.pow_mul, Nat.mul_comm w]; rfl)
  rw [mem_def, show (marked m g).toList = l from toList_of (g := marked m g) h1, h2]
  constructor
  · rintro ⟨j, hj, ht⟩
    obtain ⟨i, hi, rfl, _, hp⟩ := (h.testBit j).mp hj
    exact ⟨⟨i, hi⟩, hp, by rw [e]; exact ht⟩
  · rintro ⟨i, hp, ht⟩
    exact ⟨i * w, (h.testBit _).mpr ⟨i, i.isLt, rfl, i.isLt, hp⟩, by rw [← e]; exact ht⟩

end Yield

/-! ## Sizes that are variables: parts of a word, and all of several masks -/

namespace Bits.Marks
variable {n s : Nat} {P : Nat → Prop}

/-- `f lo ||| f (lo + 1) ||| … ||| f (hi - 1)`, joined with `acc`. -/
@[specialize] def unionU (f : UInt64 → UInt64) (hi lo acc : UInt64) : UInt64 := if _h : lo < hi then unionU f hi (lo + 1) (acc ||| f lo) else acc
termination_by hi.toNat - lo.toNat
decreasing_by
  have := UInt64.lt_iff_toNat_lt.mp ‹_›
  have := Yield.succ_toNat ‹_›
  omega

/-- The slots that are marked in one of them. -/
theorem union {f : UInt64 → UInt64} {R : Nat → Nat → Prop} {hi lo acc : UInt64} (h : ∀ c, lo ≤ c → c < hi → Marks n s (R c.toNat) (f c)) (ha : Marks n s P acc) :
    Marks n s (fun i => P i ∨ ∃ c, lo.toNat ≤ c ∧ c < hi.toNat ∧ R c i) (Marks.unionU f hi lo acc) := by
  fun_induction Marks.unionU f hi lo acc generalizing P with
  | case1 lo acc hl ih =>
    have e := Yield.succ_toNat hl
    have hl' := UInt64.lt_iff_toNat_lt.mp hl
    refine (ih (fun c hc hc' => h c (UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp hc; omega)) hc') (ha.or (h lo (UInt64.le_refl _) hl))).congr fun i _ => ?_
    rw [or_assoc]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (h | ⟨c, h1, h2, h3⟩)
      · exact ⟨_, Nat.le_refl _, hl', h⟩
      · exact ⟨c, by omega, h2, h3⟩
    · rintro ⟨c, h1, h2, h3⟩
      by_cases hc : c = lo.toNat
      · exact .inl (hc ▸ h3)
      · exact .inr ⟨c, by omega, h2, h3⟩
  | case2 lo acc hl =>
    have := mt UInt64.lt_iff_toNat_lt.mpr hl
    exact ha.congr fun i _ => ⟨.inl, fun h => h.elim id fun ⟨c, h1, h2, _⟩ => by omega⟩

theorem zero : Marks n s (fun _ => False) 0 := ⟨by simp⟩

/-- The bits of `w` from `k` on, `n` of them. -/
@[inline] def part (w k n : UInt64) : UInt64 := (w >>> k) &&& (1 <<< n - 1)

theorem testBit_part {w k n : UInt64} (hk : k.toNat < 64) (hn : n.toNat < 64) (i : Nat) : (part w k n).toNat.testBit i = (decide (i < n.toNat) && w.toNat.testBit (k.toNat + i)) := by
  have h1 : 1 ≤ 1 <<< n.toNat % 2 ^ 64 := by
    rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hn)]; exact Nat.two_pow_pos _
  have h2 : ((1 : UInt64) <<< n - 1).toNat = 2 ^ n.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hn]; exact h1)), UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hn]
    simp only [UInt64.toNat_one]
    rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hn)]
  rw [part, UInt64.toNat_and, Nat.testBit_and, h2, Nat.testBit_two_pow_sub_one, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.testBit_shiftRight, Bool.and_comm]

theorem of_part {w k n : UInt64} (hk : k.toNat < 64) (hn : n.toNat < 64) : Marks n.toNat 1 (fun i => w.toNat.testBit (k.toNat + i) = true) (part w k n) := ⟨fun j => by
  rw [testBit_part hk hn]; simp; grind⟩

end Bits.Marks
