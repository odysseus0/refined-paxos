module

public import Flat.Probe

@[expose] public section

/-! # Taking a value out of a table

A free slot in the middle of a run would hide the values behind it. So the slot of the erased value is a hole that is filled again: go through
the slots behind it, move the first value whose probing passes the hole into the hole, and go on with the slot that it left. At the first free
slot, no value needs the hole. -/

namespace Flat.Probe

variable {α : Type} {h : α → Nat} {cap : Nat} {f : Nat → Option α}

/-- Emptying slot `i`. -/
def clr (f : Nat → Option α) (i : Nat) : Nat → Option α := fun j => if j = i then none else f j

theorem at'_at' (s d e : Nat) : at' cap (at' cap s d) e = at' cap s (d + e) := by simp [at', Nat.add_assoc]

theorem at'_inj {s d e : Nat} (hd : d < cap) (he : e < cap) (heq : at' cap s d = at' cap s e) : d = e := by
  unfold at' at heq
  have h1 := Nat.div_add_mod (s + d) cap
  have h2 := Nat.div_add_mod (s + e) cap
  rcases Nat.lt_trichotomy ((s + d) / cap) ((s + e) / cap) with hlt | heq' | hlt
  · have := Nat.mul_le_mul_left cap (Nat.succ_le_of_lt hlt); rw [Nat.mul_succ] at this; omega
  · rw [heq'] at h1; omega
  · have := Nat.mul_le_mul_left cap (Nat.succ_le_of_lt hlt); rw [Nat.mul_succ] at this; omega

theorem at'_ne {i m : Nat} (hi : i < cap) (h0 : 0 < m) (hm : m < cap) : at' cap i m ≠ i := fun h => by
  have := at'_inj (s := i) (d := m) (e := 0) hm (by omega) (by rw [h, at', Nat.add_zero, Nat.mod_eq_of_lt hi])
  omega

/-- How many steps it is from `s` to slot `j`. -/
def away (cap s j : Nat) : Nat := ((List.range cap).find? fun d => at' cap s d == j).getD 0

theorem away_spec {j : Nat} (hj : j < cap) (s : Nat) : away cap s j < cap ∧ at' cap s (away cap s j) = j := by
  obtain ⟨d, hd, e⟩ := at'_surj hj s
  unfold away
  match he : (List.range cap).find? _ with
  | none => exact absurd e (by simpa using List.find?_eq_none.mp he d (List.mem_range.mpr hd))
  | some d' => exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some he), by simpa using List.find?_some he⟩

/-- Slot `i` was emptied, and every slot between it and `j` holds a value whose probing does not pass `i`. -/
structure Hole (h : α → Nat) (cap : Nat) (f : Nat → Option α) (i j : Nat) : Prop where
  lt : i < cap
  hole : f i = none
  path : ∀ k < cap, ∀ a, f k = some a → ∃ d < cap, at' cap (h a) d = k ∧
    ∀ e < d, (f (at' cap (h a) e) = none → at' cap (h a) e = i) ∧ f (at' cap (h a) e) ≠ some a
  scan : ∃ m, 0 < m ∧ m < cap ∧ at' cap i m = j ∧ ∀ m', 0 < m' → m' < m → f (at' cap i m') ≠ none ∧
    ∀ a, f (at' cap i m') = some a → ∀ d < cap, at' cap (h a) d = at' cap i m' → ∀ e < d, at' cap (h a) e ≠ i
  more : ∃ k < cap, k ≠ i ∧ f k = none

theorem Good.lt (hg : Good h cap f) {k : Nat} (hk : k < cap) {a : α} (e : f k = some a) :
    ∃ d < cap, at' cap (h a) d = k ∧ ∀ e < d, f (at' cap (h a) e) ≠ none ∧ f (at' cap (h a) e) ≠ some a := by
  obtain ⟨d, h1, h2⟩ := hg k hk a e
  refine ⟨d, Nat.lt_of_not_le fun hle => (h2 (d - cap) (by omega)).2 ?_, h1, h2⟩
  rw [← e, ← h1]; congr 1
  rw [at', at', show h a + d = h a + (d - cap) + cap by omega, Nat.add_mod_right]

theorem Good.hole (hg : Good h cap f) {i : Nat} (hi : i < cap) (hf : f i ≠ none) (hfree : ∃ k < cap, f k = none) :
    Hole h cap (clr f i) i (at' cap i 1) := by
  obtain ⟨k, hk, e⟩ := hfree
  have hki : k ≠ i := fun h => hf (h ▸ e)
  refine ⟨hi, by simp [clr], fun k hk a e => ?_, ⟨1, by omega, by omega, rfl, fun m h0 h1 => by omega⟩, k, hk, hki, by simp [clr, e]⟩
  have hki : k ≠ i := fun h => by simp [clr, h] at e
  obtain ⟨d, hd, h1, h2⟩ := hg.lt hk (by simpa [clr, hki] using e)
  refine ⟨d, hd, h1, fun e he => ?_⟩
  have := h2 e he
  unfold clr
  split <;> simp_all

theorem Hole.good {i j : Nat} (hh : Hole h cap f i j) (hj : f j = none) : Good h cap f := by
  intro k hk a e
  obtain ⟨d, hd, h1, h2⟩ := hh.path k hk a e
  refine ⟨d, h1, fun e he => ⟨fun h0 => ?_, (h2 e he).2⟩⟩
  have hi := (h2 e he).1 h0
  obtain ⟨m, m0, m1, m2, m3⟩ := hh.scan
  have hk' : at' cap i (d - e) = k := by rw [← hi, at'_at', show e + (d - e) = d by omega, h1]
  rcases Nat.lt_trichotomy (d - e) m with hlt | heq | hlt
  · exact (m3 (d - e) (by omega) hlt).2 a (by rw [hk']; assumption) d hd (by rw [h1, hk']) e he hi
  · subst heq; rw [m2] at hk'; subst hk'; simp_all
  · have h3 : at' cap (h a) (e + m) = j := by rw [← at'_at', hi, m2]
    have := (h2 (e + m) (by omega)).1 (by rw [h3, hj])
    exact at'_ne hh.lt m0 m1 (by rw [m2, ← h3, this])

/-- There is a next slot, because some other slot is free. -/
theorem Hole.room {i j m : Nat} (hh : Hole h cap f i j) (h1 : m < cap) (h2 : at' cap i m = j) (hj : f j ≠ none)
    (h3 : ∀ m', 0 < m' → m' < m → f (at' cap i m') ≠ none) : m + 1 < cap := by
  obtain ⟨k, hk, hki, e⟩ := hh.more
  obtain ⟨d, hd, rfl⟩ := at'_surj hk i
  refine Nat.lt_of_not_le fun hle => ?_
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0; exact hki (by rw [at', Nat.add_zero, Nat.mod_eq_of_lt hh.lt])
  · by_cases hdm : d = m
    · subst hdm; exact hj (h2 ▸ e)
    · exact h3 d h0 (by omega) e

theorem Hole.keep {i j : Nat} (hh : Hole h cap f i j) {a : α} (hj : f j = some a) {d m : Nat} (hd : d < cap) (hdj : at' cap (h a) d = j)
    (hm : m < cap) (hmj : at' cap i m = j) (hlt : d < m) : Hole h cap f i (at' cap j 1) := by
  refine ⟨hh.lt, hh.hole, hh.path, ?_, hh.more⟩
  obtain ⟨m, m0, m1, m2, m3⟩ := hh.scan
  obtain rfl := at'_inj hm m1 (hmj.trans m2.symm)
  refine ⟨m + 1, by omega, hh.room m1 m2 (by simp [hj]) fun m' h0 h1 => (m3 m' h0 h1).1, by rw [← at'_at', m2], fun m' h0 h1 => ?_⟩
  by_cases hmm : m' = m
  · subst hmm
    rw [m2]
    refine ⟨by simp [hj], fun b hb d' hd' e' e he hi => ?_⟩
    obtain rfl : a = b := by simpa [hj] using hb
    obtain rfl := at'_inj hd hd' (hdj.trans e'.symm)
    have h4 : at' cap (h a) (e + m') = at' cap (h a) d := by rw [← at'_at', hi, m2, hdj]
    by_cases h5 : e + m' < cap
    · have := at'_inj h5 hd h4; omega
    · have h6 : at' cap (h a) (e + m') = at' cap (h a) (e + m' - cap) := by
        rw [at', at', show h a + (e + m') = h a + (e + m' - cap) + cap by omega, Nat.add_mod_right]
      have := at'_inj (by omega) hd (h6.symm.trans h4); omega
  · exact m3 m' h0 (by omega)

/-- After the value of slot `j` has moved into the hole. -/
def shift (f : Nat → Option α) (i j : Nat) (a : α) : Nat → Option α := clr (put f i a) j

theorem Hole.move {i j : Nat} (hh : Hole h cap f i j) {a : α} (hj : f j = some a) {d m : Nat} (hd : d < cap) (hdj : at' cap (h a) d = j)
    (hm : m < cap) (hmj : at' cap i m = j) (hle : m ≤ d) : Hole h cap (shift f i j a) j (at' cap j 1) := by
  have hij : i ≠ j := fun e => by have := hh.hole; simp_all
  have hjc : j < cap := hdj ▸ at'_lt (by omega) ..
  have hi : at' cap (h a) (d - m) = i := by
    obtain ⟨e, he, e1⟩ := at'_surj hh.lt (h a)
    have h4 : at' cap (h a) (e + m) = at' cap (h a) d := by rw [← at'_at', e1, hmj, hdj]
    by_cases h5 : e + m < cap
    · have := at'_inj h5 hd h4; rw [← e1]; congr 1; omega
    · have h6 : at' cap (h a) (e + m) = at' cap (h a) (e + m - cap) := by
        rw [at', at', show h a + (e + m) = h a + (e + m - cap) + cap by omega, Nat.add_mod_right]
      have := at'_inj (by omega) hd (h6.symm.trans h4); omega
  obtain ⟨_, m0, m1, m2, _⟩ := hh.scan
  obtain rfl := at'_inj hm m1 (hmj.trans m2.symm)
  -- `a` is in no other slot
  have one : ∀ k < cap, f k = some a → k = j := fun k hk e => by
    obtain ⟨d1, _, h1, h2⟩ := hh.path k hk a e
    obtain ⟨d2, _, h3, h4⟩ := hh.path j hjc a hj
    rcases Nat.lt_trichotomy d1 d2 with hlt | heq | hlt
    · exact absurd (h1 ▸ e) (h4 d1 hlt).2
    · rw [← h1, ← h3, heq]
    · exact absurd (h3 ▸ hj) (h2 d2 hlt).2
  refine ⟨hjc, by simp [shift, clr], fun k hk b e => ?_, ⟨1, by omega, by omega, rfl, fun m h0 h1 => by omega⟩, ?_⟩
  · have hkj : k ≠ j := fun h => by simp [shift, clr, h] at e
    by_cases hki : k = i
    · obtain rfl : a = b := (by simpa [shift, clr, hkj, put, hki] using e : ¬i = j ∧ a = b).2
      refine ⟨d - m, by omega, by rw [hi, hki], fun e he => ?_⟩
      have h1 : at' cap (h a) e ≠ i := fun h0 => by have := at'_inj (by omega) (by omega) (h0.trans hi.symm); omega
      have h2 : at' cap (h a) e ≠ j := fun h0 => by have := at'_inj (by omega) hd (h0.trans hdj.symm); omega
      obtain ⟨d', hd', h3, h4⟩ := hh.path j hjc a hj
      obtain rfl := at'_inj hd hd' (hdj.trans h3.symm)
      have := h4 e (by omega)
      simp only [shift, clr, put, ite_eq_right h1, ite_eq_right h2]
      exact ⟨fun h0 => absurd (this.1 h0) h1, this.2⟩
    · have e : f k = some b := by simpa [shift, clr, hkj, put, hki] using e
      obtain ⟨d', hd', h3, h4⟩ := hh.path k hk b e
      refine ⟨d', hd', h3, fun e' he => ?_⟩
      have := h4 e' he
      by_cases h2 : at' cap (h b) e' = j
      · simp [shift, clr, h2]
      · by_cases h1 : at' cap (h b) e' = i
        · have hab : a ≠ b := fun h0 => hkj (one k hk (h0 ▸ e))
          simp [shift, clr, put, h1, hij, hab]
        · simp only [shift, clr, put, ite_eq_right h1, ite_eq_right h2]
          exact ⟨fun h0 => absurd (this.1 h0) h1, this.2⟩
  · obtain ⟨k, hk, hki, e⟩ := hh.more
    have hkj : k ≠ j := fun h => by simp_all
    exact ⟨k, hk, hkj, by simp [shift, clr, put, hki, hkj, e]⟩

theorem used_clr {i n : Nat} (hf : f i ≠ none) : used (clr f i) n + (if i < n then 1 else 0) = used f n := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    simp only [used, clr]
    by_cases hin : n = i
    · subst hin
      have : (f n).isSome := by simpa [Option.isSome_iff_ne_none] using hf
      simp [this] at ih ⊢; exact ih
    · by_cases h2 : i < n
      · simp [hin, h2, show i < n + 1 by omega] at ih ⊢; omega
      · simp [hin, h2, show ¬ i < n + 1 by omega] at ih ⊢; omega

theorem has_clr (hg : Good h cap f) {i : Nat} (hi : i < cap) {a b : α} (e : f i = some a) : Has cap (clr f i) b ↔ Has cap f b ∧ b ≠ a := by
  constructor
  · rintro ⟨k, hk, h1⟩
    have hki : k ≠ i := fun h => by simp [clr, h] at h1
    have h1 : f k = some b := by simpa [clr, hki] using h1
    exact ⟨⟨k, hk, h1⟩, fun h => hki (hg.inj hk hi (h ▸ h1) e)⟩
  · rintro ⟨⟨k, hk, h1⟩, hne⟩
    have hki : k ≠ i := fun h => hne (by simpa [h, e] using h1.symm)
    exact ⟨k, hk, by simp [clr, hki, h1]⟩

theorem has_shift {i j : Nat} (hi : i < cap) (hj : j < cap) (hij : i ≠ j) {a b : α} (e : f i = none) (e' : f j = some a) :
    Has cap (shift f i j a) b ↔ Has cap f b := by
  constructor
  · rintro ⟨k, hk, h1⟩
    have hkj : k ≠ j := fun h => by simp [shift, clr, h] at h1
    by_cases hki : k = i
    · subst hki
      obtain rfl : a = b := by simpa [shift, clr, hkj, put] using h1
      exact ⟨j, hj, e'⟩
    · exact ⟨k, hk, by simpa [shift, clr, hkj, put, hki] using h1⟩
  · rintro ⟨k, hk, h1⟩
    by_cases hkj : k = j
    · subst hkj; exact ⟨i, hi, by simp [shift, clr, hij, put, ← h1, e']⟩
    · have hki : k ≠ i := fun h => by simp_all
      exact ⟨k, hk, by simp [shift, clr, hkj, put, hki, h1]⟩

theorem used_shift {i j : Nat} (hi : i < cap) (hj : j < cap) (hij : i ≠ j) {a : α} (e : f i = none) (e' : f j = some a) :
    used (shift f i j a) cap = used f cap := by
  have h1 := used_clr (f := put f i a) (i := j) (n := cap) (by simp [put, hij.symm, e'])
  rw [used_put e, ite_eq_left hi, ite_eq_left hj] at h1
  unfold shift; omega

end Flat.Probe
