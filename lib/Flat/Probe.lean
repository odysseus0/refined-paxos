module

@[expose] public section

/-! # Open addressing, on a function

A table of `cap` slots is a function `f : Nat → Option α`. Everything a hash set has to get right about
probing is proved here, away from bytes and machine words. -/

namespace Flat.Probe

variable {α : Type} {h : α → Nat} {cap : Nat} {f : Nat → Option α}

/-- Where probing for `a` is after `d` steps. -/
def at' (cap s d : Nat) : Nat := (s + d) % cap

/-- `d` is the first step at which probing from `s` finds `a` or a free slot. -/
structure Stops (cap : Nat) (f : Nat → Option α) (s : Nat) (a : α) (d : Nat) : Prop where
  here : f (at' cap s d) = none ∨ f (at' cap s d) = some a
  before : ∀ e < d, f (at' cap s e) ≠ none ∧ f (at' cap s e) ≠ some a

/-- Each stored value can be found: probing for it meets neither a free slot nor the value before its place. -/
def Good (h : α → Nat) (cap : Nat) (f : Nat → Option α) : Prop :=
  ∀ i < cap, ∀ a, f i = some a → ∃ d, at' cap (h a) d = i ∧
    ∀ e < d, f (at' cap (h a) e) ≠ none ∧ f (at' cap (h a) e) ≠ some a

/-- The value is in the table. -/
def Has (cap : Nat) (f : Nat → Option α) (a : α) : Prop := ∃ i < cap, f i = some a

theorem at'_lt (hc : 0 < cap) (s d : Nat) : at' cap s d < cap := Nat.mod_lt _ hc

theorem at'_succ (s d : Nat) : at' cap s (d + 1) = (at' cap s d + 1) % cap := by
  simp [at', ← Nat.add_assoc]

/-- Probing reaches every slot within `cap` steps. -/
theorem at'_surj {i : Nat} (hi : i < cap) (s : Nat) : ∃ d < cap, at' cap s d = i := by
  have hs : s % cap < cap := Nat.mod_lt _ (by omega)
  refine ⟨(i + cap - s % cap) % cap, Nat.mod_lt _ (by omega), ?_⟩
  unfold at'
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases hle : s % cap ≤ i
  · rw [show i + cap - s % cap = (i - s % cap) + cap by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i - s % cap < cap by omega), show s % cap + (i - s % cap) = i by omega,
      Nat.mod_eq_of_lt hi]
  · rw [Nat.mod_eq_of_lt (show i + cap - s % cap < cap by omega),
      show s % cap + (i + cap - s % cap) = i + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem Good.congr {g : Nat → Option α} (hg : Good h cap f) (hfg : ∀ i < cap, g i = f i) : Good h cap g := by
  intro i hi a e
  obtain ⟨d, h1, h2⟩ := hg i hi a (hfg i hi ▸ e)
  exact ⟨d, h1, fun e he => by rw [hfg _ (at'_lt (by omega) ..)]; exact h2 e he⟩

theorem Has.congr {g : Nat → Option α} (hfg : ∀ i < cap, g i = f i) {a : α} : Has cap g a ↔ Has cap f a := by
  constructor <;> rintro ⟨i, hi, e⟩
  · exact ⟨i, hi, hfg i hi ▸ e⟩
  · exact ⟨i, hi, (hfg i hi).trans e⟩

/-- Probing that stopped short of `a` shows that `a` is not in the table, and it is in one place only. -/
theorem Good.eq_stop (hg : Good h cap f) {a : α} {d i : Nat} (hd : Stops cap f (h a) a d) (hi : i < cap)
    (e : f i = some a) : i = at' cap (h a) d := by
  obtain ⟨d', rfl, hb⟩ := hg i hi a e
  rcases Nat.lt_trichotomy d d' with hlt | rfl | hlt
  · exact absurd hd.here (not_or.mpr (hb d hlt))
  · rfl
  · exact absurd e (hd.before d' hlt).2

theorem Good.has_iff (hg : Good h cap f) (hc : 0 < cap) {a : α} {d : Nat}
    (hd : Stops cap f (h a) a d) : f (at' cap (h a) d) = some a ↔ Has cap f a :=
  ⟨fun e => ⟨_, at'_lt hc .., e⟩, fun ⟨_, hi, e⟩ => hg.eq_stop hd hi e ▸ e⟩

/-- Overwriting slot `i`. -/
def put (f : Nat → Option α) (i : Nat) (a : α) : Nat → Option α := fun j => if j = i then some a else f j

/-- Storing `a` where probing for it stopped keeps every value findable. -/
theorem Good.put (hg : Good h cap f) {a : α} {d : Nat} (hd : Stops cap f (h a) a d) :
    Good h cap (put f (at' cap (h a) d) a) := by
  intro i hi b hb
  by_cases hib : i = at' cap (h a) d
  · subst hib
    obtain rfl : a = b := by simpa [Probe.put] using hb
    refine ⟨d, rfl, fun e he => ?_⟩
    have := hd.before e he
    have hne : at' cap (h a) e ≠ at' cap (h a) d := fun h0 => absurd hd.here (not_or.mpr (h0 ▸ this))
    rw [Probe.put, ite_eq_right hne]
    exact this
  · have hb : f i = some b := by simpa [Probe.put, hib] using hb
    obtain ⟨d', e, hbf⟩ := hg i hi b hb
    refine ⟨d', e, fun e he => ?_⟩
    have := hbf e he
    unfold Probe.put
    split
    · refine ⟨by simp, fun h0 => hib ?_⟩
      obtain rfl : a = b := by simpa using h0
      exact hg.eq_stop hd hi hb
    · exact this

theorem has_put {a b : α} {i : Nat} (hi : i < cap) (hfree : f i = none ∨ f i = some a) :
    Has cap (put f i a) b ↔ b = a ∨ Has cap f b := by
  constructor
  · rintro ⟨j, hj, e⟩
    unfold put at e
    split at e
    · exact .inl (by simpa using e.symm)
    · exact .inr ⟨j, hj, e⟩
  · rintro (rfl | ⟨j, hj, e⟩)
    · exact ⟨i, hi, by simp [put]⟩
    · by_cases hji : j = i
      · subst hji
        rcases hfree with h0 | h0
        · simp [h0] at e
        · exact ⟨j, hj, by simp [put, ← e, h0]⟩
      · exact ⟨j, hj, by simp [put, hji, e]⟩

/-- How many of the first `n` slots are taken. -/
def used (f : Nat → Option α) : Nat → Nat
  | 0 => 0
  | n + 1 => used f n + if (f n).isSome then 1 else 0

theorem used_le (n : Nat) : used f n ≤ n := by
  induction n with
  | zero => simp [used]
  | succ n ih => unfold used; split <;> omega

theorem exists_free {n : Nat} (hlt : used f n < n) : ∃ i < n, f i = none := by
  induction n with
  | zero => simp at hlt
  | succ n ih =>
    by_cases hf : f n = none
    · exact ⟨n, by omega, hf⟩
    · have : (f n).isSome := by simpa [Option.isSome_iff_ne_none] using hf
      simp only [used, this, ite_true] at hlt
      obtain ⟨i, hi, e⟩ := ih (by omega)
      exact ⟨i, by omega, e⟩

theorem used_congr {g : Nat → Option α} {n : Nat} (hfg : ∀ i < n, f i = g i) : used f n = used g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [used, ih fun i hi => hfg i (by omega), hfg n (by omega)]

theorem used_put {i n : Nat} {a : α} (hf : f i = none) :
    used (put f i a) n = used f n + if i < n then 1 else 0 := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    simp only [used, ih, put]
    by_cases hin : n = i
    · subst hin; simp [hf]
    · by_cases h2 : i < n
      · simp [hin, h2, show i < n + 1 by omega]; omega
      · simp [hin, h2, show ¬ i < n + 1 by omega]

/-- With a free slot, probing stops within `cap` steps. -/
theorem exists_stops [DecidableEq α] (hfree : ∃ i < cap, f i = none) (s : Nat) (a : α) :
    ∃ d < cap, Stops cap f s a d := by
  obtain ⟨i, hi, e⟩ := hfree
  obtain ⟨d, hd, rfl⟩ := at'_surj hi s
  clear hi
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hb : ∃ e < d, f (at' cap s e) = none ∨ f (at' cap s e) = some a
    · obtain ⟨e', he', hor⟩ := hb
      rcases hor with h0 | h0
      · exact ih e' he' (by omega) h0
      · by_cases hb2 : ∃ e < e', f (at' cap s e) = none
        · obtain ⟨e2, h2, h3⟩ := hb2
          exact ih e2 (by omega) (by omega) h3
        · -- the first hit among the steps up to `e'`
          have key : ∀ k, k ≤ e' → (∃ d < cap, Stops cap f s a d) ∨
              ∀ e < k, f (at' cap s e) ≠ none ∧ f (at' cap s e) ≠ some a := by
            intro k
            induction k with
            | zero => intro _; exact .inr (by simp)
            | succ k ihk =>
              intro hk
              rcases ihk (by omega) with h1 | h1
              · exact .inl h1
              · by_cases hx : f (at' cap s k) = none ∨ f (at' cap s k) = some a
                · exact .inl ⟨k, by omega, hx, h1⟩
                · right
                  intro e he
                  by_cases hek : e = k
                  · subst hek; simpa [not_or] using hx
                  · exact h1 e (by omega)
          rcases key e' (Nat.le_refl _) with h1 | h1
          · exact h1
          · exact ⟨e', by omega, .inr h0, h1⟩
    · exact ⟨d, hd, .inl e, fun e' he' => by
        have := fun h => hb ⟨e', he', h⟩
        simpa [not_or] using this⟩

/-- Two slots never hold the same value. -/
theorem Good.inj (hg : Good h cap f) {i j : Nat} (hi : i < cap) (hj : j < cap) {a : α} (e : f i = some a)
    (e' : f j = some a) : i = j := by
  obtain ⟨d, rfl, hb⟩ := hg i hi a e
  exact (hg.eq_stop ⟨.inr e, hb⟩ hj e').symm

theorem good_empty : Good h cap (fun _ => none) := by intro i _ a e; simp at e

theorem not_has_empty {a : α} : ¬ Has cap (fun _ => none) a := by rintro ⟨_, _, e⟩; simp at e

/-! ## The first step at which something holds

Used only to show that probing ends. -/

theorem exists_least {P : Nat → Prop} (h : ∃ d, P d) : ∃ d, P d ∧ ∀ e < d, ¬ P e := by
  obtain ⟨d, hd⟩ := h
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hb : ∃ e < d, P e
    · obtain ⟨e, he, hp⟩ := hb; exact ih e he hp
    · exact ⟨d, hd, fun e he hp => hb ⟨e, he, hp⟩⟩

noncomputable def least (P : Nat → Prop) (h : ∃ d, P d) : Nat := Classical.choose (exists_least h)

theorem least_succ {P Q : Nat → Prop} (hP : ∃ d, P d) (hQ : ∃ d, Q d) (h0 : ¬ P 0) (hs : ∀ d, Q d ↔ P (d + 1)) :
    least Q hQ < least P hP := by
  have hp := Classical.choose_spec (exists_least hP)
  have hq := Classical.choose_spec (exists_least hQ)
  change P (least P hP) ∧ _ at hp
  change Q (least Q hQ) ∧ _ at hq
  match hl : least P hP with
  | 0 => rw [hl] at hp; exact absurd hp.1 h0
  | n + 1 =>
    rw [hl] at hp
    exact Nat.lt_succ_of_le (Nat.le_of_not_lt fun h => hq.2 n h ((hs n).mpr hp.1))

/-- The slot where probing stops, computed step by step. The compiled search is proved to find the same one. -/
def find [DecidableEq α] (cap : Nat) (f : Nat → Option α) (s : Nat) (a : α) : Nat :=
  ((List.range cap).find? fun d => f (at' cap s d) == none || f (at' cap s d) == some a).getD 0

theorem find_stops [DecidableEq α] (hfree : ∃ i < cap, f i = none) (s : Nat) (a : α) :
    Stops cap f s a (find cap f s a) := by
  obtain ⟨d, hd, hs⟩ := exists_stops hfree s a
  unfold find
  match he : (List.range cap).find? _ with
  | none =>
    have := List.find?_eq_none.mp he d (List.mem_range.mpr hd)
    exact absurd hs.here (by simpa using this)
  | some d' =>
    have h1 := List.find?_some he
    refine ⟨by simpa using h1, fun e he' => ?_⟩
    have := (List.find?_range_eq_some.mp he).2.2 e he'
    simpa [Option.isSome_iff_ne_none] using this

end Flat.Probe
