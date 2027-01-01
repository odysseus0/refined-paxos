import Paxos
import VeilRefine.Model
import VeilRefine.Sets
import VeilRefine.Steps

/-! # The Paxos of `Paxos/Protocol.lean` is Veil's

Nothing in [`Paxos`](../README.md) uses Veil. This file is about both: `same_steps` says that Veil's own `Examples/TLA/Paxos.lean`, as it stands, has the same states and the same steps, for every number of acceptors, values and ballots.
Two things are left out of "the same steps": the names, since Veil's have fewer parts, and steps that change nothing, such as opening a ballot twice, which Veil's guard rules out. `UnlabelledTr` and `ReflGen` say so. -/

veil_model "Examples/TLA/Paxos.lean"

open Veil

namespace VeilPaxos
open Paxos _root_.Refinement _root_.Refinement.Cslib _root_.Refinement.Relator _root_.Refinement.Relation
open FastPaxos (paxos Majority Consistent)
variable (A V mb : Nat) [NeZero A] [NeZero V]

/-- The sizes and the kinds of sets that the example's own `#model_check` uses. -/
noncomputable abbrev system := Paxos.relationalTransitionSystem (Fin A) (Fin V) (MinQuorum (Fin A)) mb (OrdList (PaxosMsg (Fin A) (Fin V) mb)) (OrdList (Fin A))
abbrev State := Paxos.State (Paxos.FieldAbstractType (Fin A) (Fin V) (MinQuorum (Fin A)) mb (OrdList (PaxosMsg (Fin A) (Fin V) mb)) (OrdList (Fin A)))
abbrev Theory := Paxos.Theory (Fin A) (Fin V) (MinQuorum (Fin A)) mb (OrdList (PaxosMsg (Fin A) (Fin V) mb)) (OrdList (Fin A))

variable {A V mb}
variable (th : Theory A V mb) (s t : State A V mb)

/-! ## What Veil's actions do -/

theorem init_iff : (system A V mb).init th s ↔ ⟨TSet.empty, fun _ => 0, fun _ => 0, fun _ => none⟩ = s := Iff.rfl

theorem step1a (b) : (system A V mb).tr th s (.Phase1a b) t ↔
    ¬ b = 0 ∧ ¬ .phase1a b ∈ s.msgs ∧ { s with msgs := TSet.insert (.phase1a b) s.msgs } = t := by
  classical
  veil_step Paxos
  refine and_congr .rfl (and_congr ⟨fun h k => h ⟨_, k⟩ (by simp), fun h ⟨m, k⟩ e => h ?_⟩ .rfl)
  cases m <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at e; exact e ▸ k

theorem step1b (a) : (system A V mb).tr th s (.Phase1b a) t ↔ ∃ b, .phase1a b ∈ s.msgs ∧ s.maxBal a < b ∧
    { s with msgs := TSet.insert (.phase1b a b (s.maxVBal a) (s.maxVal a)) s.msgs, maxBal := fun x => if a = x then b else s.maxBal x } = t := by
  classical
  veil_step Paxos
  constructor
  · rintro ⟨m, k, h, e⟩; cases m <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at h; exact ⟨_, k, h, e⟩
  · rintro ⟨b, k, h, e⟩; exact ⟨_, k, by simpa using h, e⟩

theorem step2b (a) : (system A V mb).tr th s (.Phase2b a) t ↔ ∃ b v, .phase2a b v ∈ s.msgs ∧ s.maxBal a ≤ b ∧
    { s with msgs := TSet.insert (.phase2b a b v) s.msgs, maxBal := fun x => if a = x then b else s.maxBal x,
             maxVBal := fun x => if a = x then b else s.maxVBal x, maxVal := fun x => if a = x then some v else s.maxVal x } = t := by
  classical
  veil_step Paxos
  constructor
  · rintro ⟨m, k, h, e⟩; cases m <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at h; exact ⟨_, _, k, h, e⟩
  · rintro ⟨b, v, k, h, e⟩; exact ⟨_, k, by simpa using h, e⟩

theorem step2a (b) : (system A V mb).tr th s (.Phase2a b) t ↔ ¬ b = 0 ∧ (∀ v, ¬ .phase2a b v ∈ s.msgs) ∧ ∃ v, ∃ (Q : MinQuorum (Fin A)) (S : OrdList (Fin A)),
    (∀ a, a ∈ Q → a ∈ S ∧ ∃ c w, .phase1b a b c w ∈ s.msgs) ∧
    ((∀ a c w, a ∈ S → .phase1b a b c w ∈ s.msgs → c = 0) ∨
      ∃ c, c < b ∧ ¬ c = 0 ∧ (∀ a c' w, a ∈ S → .phase1b a b c' w ∈ s.msgs → c' ≤ c) ∧ ∃ a, a ∈ S ∧ .phase1b a b c (some v) ∈ s.msgs) ∧
    { s with msgs := TSet.insert (.phase2a b v) s.msgs } = t := by
  classical
  veil_step Paxos
  simp only [eqWithoutSubst, exists_eq_left]
  refine and_congr .rfl (and_congr ⟨fun h v k => h ⟨_, k⟩ (by simp), fun h ⟨m, k⟩ e => ?_⟩ (exists_congr fun v => exists_congr fun Q => exists_congr fun S =>
    and_congr (forall_congr' fun a => imp_congr_right fun _ => ?_) (and_congr (or_congr ?_ (exists_congr fun c => and_congr .rfl (and_congr ?_ (and_congr ?_ ?_)))) .rfl)))
  · cases m <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at e; exact h _ (e ▸ k)
  · simp only [Subtype.exists, OrdList.mem_filter]
    constructor
    · rintro ⟨m, ⟨⟨k, hb⟩, ha⟩, e⟩; cases m <;> simp_all; exact ⟨ha, _, _, k⟩
    · rintro ⟨ha, c, w, k⟩; exact ⟨_, ⟨⟨k, by simp⟩, ha⟩, by simp⟩
  · simp only [Subtype.forall, OrdList.mem_filter]
    constructor
    · intro h a c w ha k; have := h _ ⟨⟨k, by simp⟩, ha⟩; simp only [decide_eq_true_eq] at this; exact this
    · rintro h m ⟨⟨k, hb⟩, ha⟩; cases m <;> simp only [beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at hb ha ⊢; exact h _ _ _ ha (hb ▸ k)
  · exact not_congr ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  · simp only [Subtype.forall, OrdList.mem_filter]
    constructor
    · intro h a c w ha k; have := h _ ⟨⟨k, by simp⟩, ha⟩; simp only [decide_eq_true_eq] at this; exact this
    · rintro h m ⟨⟨k, hb⟩, ha⟩; cases m <;> simp only [beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at hb ha ⊢; exact h _ _ _ ha (hb ▸ k)
  · simp only [Subtype.exists, OrdList.mem_filter]
    constructor
    · rintro ⟨m, ⟨⟨k, hb⟩, ha⟩, e⟩; cases m <;> simp_all; exact ⟨_, ha, k⟩
    · rintro ⟨a, ha, k⟩; exact ⟨_, ⟨⟨k, by simp⟩, ha⟩, by simp⟩

/-! ## The same states -/

section
omit [NeZero A] [NeZero V]
abbrev Ours (A V mb : Nat) := FastPaxos.State (Fin A) (Fin V) (Fin (mb + 1))

/-- Veil's ballot 0 is "none", and the ballots start at 1. -/
def num : Option (Fin (mb + 1)) → BallotTy mb
  | none => 0
  | some b => b.succ

def msg : FastPaxos.Message (Fin A) (Fin V) (Fin (mb + 1)) → PaxosMsg (Fin A) (Fin V) mb
  | .prepare b => .phase1a b.succ
  | .promise a b last => .phase1b a b.succ (num (last.map (·.1))) (last.map (·.2))
  | .propose b v => .phase2a b.succ v
  | .accepted a b v => .phase2b a b.succ v

/-- Veil's state `s` and ours, `x`, say the same. The last two lines hold wherever Paxos can get. -/
structure Same (s : State A V mb) (x : Ours A V mb) : Prop where
  msgs m : m ∈ s.msgs ↔ ∃ m' ∈ x.msgs, msg m' = m
  maxBal a : s.maxBal a = num (x.maxBal a)
  maxVBal a : s.maxVBal a = num ((x.vote a).map (·.1))
  maxVal a : s.maxVal a = (x.vote a).map (·.2)
  voted a : ∀ c ∈ x.vote a, ∃ b ∈ x.maxBal a, c.1 ≤ b
  reported a b c : .promise a b (some c) ∈ x.msgs → c.1 < b

theorem num_inj {b c : Option (Fin (mb + 1))} : num b = num c ↔ b = c := by
  cases b <;> cases c <;> simp [num, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem num_lt {o : Option (Fin (mb + 1))} {b : Fin (mb + 1)} : num o < b.succ ↔ ∀ c ∈ o, c < b := by cases o <;> simp [num]
theorem num_le {o : Option (Fin (mb + 1))} {b : Fin (mb + 1)} : num o ≤ b.succ ↔ ∀ c ∈ o, c ≤ b := by cases o <;> simp [num]

theorem pair_inj {α β : Type} {x y : Option (α × β)} (h : x.map (·.1) = y.map (·.1)) (h' : x.map (·.2) = y.map (·.2)) : x = y := by
  cases x <;> cases y <;> simp_all [Prod.ext_iff]

theorem msg_inj {m n : FastPaxos.Message (Fin A) (Fin V) (Fin (mb + 1))} (h : msg m = msg n) : m = n := by
  cases m <;> cases n <;> simp only [msg, Msg.phase1a.injEq, Msg.phase1b.injEq, Msg.phase2a.injEq, Msg.phase2b.injEq, Fin.succ_inj, num_inj, reduceCtorEq] at h
  · rw [h]
  · obtain ⟨rfl, rfl, h, h'⟩ := h; rw [pair_inj h h']
  · rw [h.1, h.2]
  · rw [h.1, h.2.1, h.2.2]

theorem one : BiUnique (Same (A := A) (V := V) (mb := mb)) := by
  constructor
  · intro s s' x h h'
    obtain ⟨_, _, _, _⟩ := s; obtain ⟨_, _, _, _⟩ := s'
    simp only [Paxos.State.mk.injEq]
    exact ⟨OrdList.ext_mem fun m => (h.msgs m).trans (h'.msgs m).symm, funext fun a => (h.maxVBal a).trans (h'.maxVBal a).symm,
      funext fun a => (h.maxBal a).trans (h'.maxBal a).symm, funext fun a => (h.maxVal a).trans (h'.maxVal a).symm⟩
  · intro s x x' h h'
    obtain ⟨_, _, _⟩ := x; obtain ⟨_, _, _⟩ := x'
    simp only [FastPaxos.State.mk.injEq]
    refine ⟨Set.ext fun m => ?_, funext fun a => num_inj.mp ((h.maxBal a).symm.trans (h'.maxBal a)), funext fun a => pair_inj (num_inj.mp ((h.maxVBal a).symm.trans (h'.maxVBal a))) ((h.maxVal a).symm.trans (h'.maxVal a))⟩
    have : (∃ n ∈ _, msg n = msg m) ↔ ∃ n ∈ _, msg n = msg m := (h.msgs (msg m)).symm.trans (h'.msgs (msg m))
    exact ⟨fun hm => let ⟨n, hn, e⟩ := this.mp ⟨m, hm, rfl⟩; msg_inj e ▸ hn, fun hm => let ⟨n, hn, e⟩ := this.mpr ⟨m, hm, rfl⟩; msg_inj e ▸ hn⟩
/-! ## What a step does to them -/

variable {s : State A V mb} {x : Ours A V mb}

theorem insert_msgs (h : Same s x) (n) (m) : m ∈ TSet.insert (msg n) s.msgs ↔ ∃ m' ∈ (insert n x.msgs : Set _), msg m' = m := by
  rw [OrdList.mem_insert, h.msgs]
  constructor
  · rintro (rfl | ⟨k, hk, e⟩); exacts [⟨n, .inl rfl, rfl⟩, ⟨k, .inr hk, e⟩]
  · rintro ⟨k, rfl | hk, e⟩; exacts [.inl e.symm, .inr ⟨k, hk, e⟩]

theorem Same.mem (h : Same s x) (m) : msg m ∈ s.msgs ↔ m ∈ x.msgs := (h.msgs _).trans ⟨fun ⟨_, h, e⟩ => msg_inj e ▸ h, fun h => ⟨m, h, rfl⟩⟩

theorem Same.promise (h : Same s x) {a b c w} : .phase1b a (Fin.succ b) c w ∈ s.msgs ↔ ∃ last, .promise a b last ∈ x.msgs ∧ num (last.map (·.1)) = c ∧ last.map (·.2) = w := by
  rw [h.msgs]
  constructor
  · rintro ⟨m, hm, e⟩; cases m <;> simp only [msg, Msg.phase1b.injEq, Fin.succ_inj, reduceCtorEq] at e
    obtain ⟨rfl, rfl, e⟩ := e; exact ⟨_, hm, e⟩
  · rintro ⟨l, hl, rfl, rfl⟩; exact ⟨_, hl, rfl⟩

theorem put {α : Type} (f : Fin A → α) (a b) : (fun x => if a = x then b else f x) = FastPaxos.set f a b := by funext x; simp only [FastPaxos.set, eq_comm]

/-- After each step, the two say the same again. -/
theorem after_prepare (h : Same s x) (b) : Same { s with msgs := TSet.insert (.phase1a (Fin.succ b)) s.msgs } { x with msgs := insert (.prepare b) x.msgs } :=
  { h with msgs := insert_msgs h (.prepare b), reported := fun a c l hl => h.reported a c l (hl.resolve_left nofun) }

theorem after_propose (h : Same s x) (b v) : Same { s with msgs := TSet.insert (.phase2a (Fin.succ b) v) s.msgs } { x with msgs := insert (.propose b v) x.msgs } :=
  { h with msgs := insert_msgs h (.propose b v), reported := fun a c l hl => h.reported a c l (hl.resolve_left nofun) }

theorem after_promise (h : Same s x) {a b} (hb : ∀ c ∈ x.maxBal a, c < b) :
    Same { s with msgs := TSet.insert (.phase1b a (Fin.succ b) (s.maxVBal a) (s.maxVal a)) s.msgs, maxBal := fun y => if a = y then b.succ else s.maxBal y }
      { x with msgs := insert (.promise a b (x.vote a)) x.msgs, maxBal := FastPaxos.set x.maxBal a (some b) } where
  msgs := by have := insert_msgs h (.promise a b (x.vote a)); rwa [msg, ← h.maxVBal, ← h.maxVal] at this
  maxBal a' := by have := h.maxBal a'; simp only [FastPaxos.set]; grind [num]
  maxVBal := h.maxVBal
  maxVal := h.maxVal
  voted a' c hc := by
    obtain ⟨d, hd, h'⟩ := h.voted a' c hc
    simp only [FastPaxos.set]; split
    · next e => exact ⟨b, rfl, Std.le_of_lt (Std.lt_of_le_of_lt h' (hb d (e ▸ hd)))⟩
    · exact ⟨d, hd, h'⟩
  reported a' b' c := by
    rintro (e | hc)
    · injection e with e1 e2 e3; subst e1 e2
      obtain ⟨d, hd, h'⟩ := h.voted _ c e3.symm; exact Std.lt_of_le_of_lt h' (hb d hd)
    · exact h.reported a' b' c hc

theorem after_accept (h : Same s x) {a b v} :
    Same { s with msgs := TSet.insert (.phase2b a (Fin.succ b) v) s.msgs, maxBal := fun y => if a = y then b.succ else s.maxBal y,
                  maxVBal := fun y => if a = y then b.succ else s.maxVBal y, maxVal := fun y => if a = y then some v else s.maxVal y }
      { msgs := insert (.accepted a b v) x.msgs, maxBal := FastPaxos.set x.maxBal a (some b), vote := FastPaxos.set x.vote a (some (b, v)) } where
  msgs := insert_msgs h (.accepted a b v)
  maxBal a' := by have := h.maxBal a'; simp only [FastPaxos.set]; grind [num]
  maxVBal a' := by have := h.maxVBal a'; simp only [FastPaxos.set]; grind [num]
  maxVal a' := by have := h.maxVal a'; simp only [FastPaxos.set]; grind
  voted a' c hc := by
    simp only [FastPaxos.set] at hc ⊢; split at hc
    · next e => cases hc; exact ⟨b, ite_eq_left e ▸ rfl, Std.le_refl b⟩
    · next e => rw [ite_eq_right e]; exact h.voted a' c hc
  reported a c l hl := h.reported a c l (hl.resolve_left nofun)

end

omit [NeZero A] in
/-- Veil's `MinQuorum` is just more than half, ours is anything more than half. -/
theorem quorum {P : Fin A → Prop} : (∃ Q : MinQuorum (Fin A), ∀ a, a ∈ Q → P a) ↔ Majority P := by
  classical
  unfold Majority
  constructor
  · rintro ⟨Q, h⟩
    have := MinQuorum.countP_eq Q
    have := List.countP_mono_left (l := List.finRange A) (p := fun a => decide (a ∈ Q)) (q := fun a => decide (P a)) fun a _ ha => decide_eq_true (h a (of_decide_eq_true ha))
    exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left 2 this)
  · intro h
    -- the first `A / 2 + 1` of those with `P`
    let l := ((List.finRange A).filter (P ·)).take (A / 2 + 1)
    have hd : l.Nodup := (List.take_sublist ..).nodup ((List.nodup_finRange A).filter _)
    have : (List.finRange A).countP (fun a => decide (a ∈ l)) = l.length := by
      rw [List.countP_eq_length_filter]
      exact Nat.le_antisymm (List.Nodup.length_le_of_subset ((List.nodup_finRange A).filter _) fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)
        (hd.length_le_of_subset fun a ha => List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true ha⟩)
    obtain ⟨Q, hQ⟩ := MinQuorum.exists_mem (this.trans (by rw [List.length_take, ← List.countP_eq_length_filter]; exact Nat.min_eq_left (by have h : A < 2 * (List.finRange A).countP (P ·) := h; omega)))
    exact ⟨Q, fun a ha => of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take (of_decide_eq_true ((hQ a).mp ha)))).2⟩

/-! ## The same steps -/

section
variable {s : State A V mb} {x : Ours A V mb}

omit [NeZero A] [NeZero V] in
/-- When a leader may propose `v` in ballot `b`: Veil's `S` with a quorum in it is our `Q`. -/
theorem may_propose (h : Same s x) (b : Fin (mb + 1)) (v) :
    (∃ (Q : MinQuorum (Fin A)) (S : OrdList (Fin A)), (∀ a, a ∈ Q → a ∈ S ∧ ∃ c w, .phase1b a b.succ c w ∈ s.msgs) ∧
      ((∀ a c w, a ∈ S → .phase1b a b.succ c w ∈ s.msgs → c = 0) ∨
        ∃ c, c < b.succ ∧ ¬ c = 0 ∧ (∀ a c' w, a ∈ S → .phase1b a b.succ c' w ∈ s.msgs → c' ≤ c) ∧ ∃ a, a ∈ S ∧ .phase1b a b.succ c (some v) ∈ s.msgs)) ↔
    ∃ Q, Majority Q ∧ (∀ a ∈ Q, ∃ last, .promise a b last ∈ x.msgs) ∧
      ((∀ c w, ¬ FastPaxos.Reported x Q b c w) ∨ ∃ c, FastPaxos.Reported x Q b c v ∧ ∀ c' w, FastPaxos.Reported x Q b c' w → c' ≤ c) := by
  have le {c c' : Fin (mb + 1)} : num (some c') ≤ num (some c) ↔ c' ≤ c := by simp [num]
  constructor
  · rintro ⟨Q, S, h1, h2⟩
    refine ⟨fun a => a ∈ S ∧ ∃ last, .promise a b last ∈ x.msgs, quorum.mp ⟨Q, fun a ha => ⟨(h1 a ha).1, ?_⟩⟩, fun a ha => ha.2, h2.imp ?_ ?_⟩
    · obtain ⟨_, c, w, hp⟩ := h1 a ha; obtain ⟨l, hl, _⟩ := h.promise.mp hp; exact ⟨l, hl⟩
    · rintro H c w ⟨a, ha, hp⟩
      exact absurd (H a _ _ ha.1 (h.promise.mpr ⟨_, hp, rfl, rfl⟩)) (Fin.succ_ne_zero c)
    · rintro ⟨c, _, hc, hm, a, ha, hp⟩
      obtain ⟨l, hl, rfl, e⟩ := h.promise.mp hp
      obtain _ | ⟨c, w⟩ := l
      · cases e
      · cases e
        exact ⟨c, ⟨a, ⟨ha, _, hl⟩, hl⟩, fun c' w ⟨a', ha', hp'⟩ => le.mp (hm a' _ _ ha'.1 (h.promise.mpr ⟨_, hp', rfl, rfl⟩))⟩
  · rintro ⟨Q, hQ, h1, h2⟩
    classical
    obtain ⟨q, hq⟩ := quorum.mpr hQ
    obtain ⟨S, hS⟩ := OrdList.exists_mem (List.finRange A) fun a => decide (a ∈ Q)
    simp only [List.mem_finRange, true_and, decide_eq_true_eq] at hS
    refine ⟨q, S, fun a ha => ⟨(hS a).mpr (hq a ha), ?_⟩, h2.imp ?_ ?_⟩
    · obtain ⟨l, hl⟩ := h1 a (hq a ha); exact ⟨_, _, h.promise.mpr ⟨l, hl, rfl, rfl⟩⟩
    · intro H a c w ha hp
      obtain ⟨l, hl, rfl, _⟩ := h.promise.mp hp
      obtain _ | ⟨c, w⟩ := l
      · rfl
      · exact absurd ⟨a, (hS a).mp ha, hl⟩ (H c w)
    · rintro ⟨c, ⟨a, ha, hp⟩, hm⟩
      refine ⟨c.succ, Fin.succ_lt_succ_iff.mpr (h.reported _ _ _ hp), Fin.succ_ne_zero c, fun a c' w ha hp => ?_, a, (hS a).mpr ha, h.promise.mpr ⟨_, hp, rfl, rfl⟩⟩
      obtain ⟨l, hl, rfl, _⟩ := h.promise.mp hp
      obtain _ | ⟨c', w⟩ := l
      · exact Fin.zero_le _
      · exact le.mpr (hm c' w ⟨a, (hS a).mp ha, hl⟩)

theorem veil_to_ours (h : Same s x) {l t} (ht : (system A V mb).tr th s l t) : ∃ μ y, (paxos Majority).Tr x μ y ∧ Same t y := by
  cases l with
  | Phase1a b =>
    obtain ⟨hb, _, rfl⟩ := (step1a ..).mp ht
    obtain ⟨b, rfl⟩ : ∃ c, Fin.succ c = b := ⟨b.pred hb, Fin.succ_pred b hb⟩
    exact ⟨_, _, .prepare b, after_prepare h b⟩
  | Phase1b a =>
    obtain ⟨b, hm, hb, rfl⟩ := (step1b ..).mp ht
    obtain ⟨m, hm', e⟩ := (h.msgs _).mp hm
    cases m <;> cases e
    rw [h.maxBal, num_lt] at hb
    exact ⟨_, _, .promise a _ hm' hb, after_promise h hb⟩
  | Phase2a b =>
    obtain ⟨hb, hn, v, Q, S, h1, h2, rfl⟩ := (step2a ..).mp ht
    obtain ⟨b, rfl⟩ : ∃ c, Fin.succ c = b := ⟨b.pred hb, Fin.succ_pred b hb⟩
    obtain ⟨Q, hQ, h1, h2⟩ := (may_propose h b v).mp ⟨Q, S, h1, h2⟩
    exact ⟨_, _, .propose b v Q (fun w hw => hn w ((h.mem (.propose b w)).mpr hw)) hQ h1 h2, after_propose h b v⟩
  | Phase2b a =>
    obtain ⟨b, v, hm, hb, rfl⟩ := (step2b ..).mp ht
    obtain ⟨m, hm', e⟩ := (h.msgs _).mp hm
    cases m <;> cases e
    rw [h.maxBal, num_le] at hb
    exact ⟨_, _, .accept a _ _ hm' hb, after_accept h⟩

theorem ours_to_veil (h : Same s x) {μ y} (hy : (paxos Majority).Tr x μ y) : y = x ∨ ∃ l t, (system A V mb).tr th s l t ∧ Same t y := by
  cases hy with
  | prepare b =>
    by_cases hb : .prepare b ∈ x.msgs
    · refine .inl ?_
      have : (insert (.prepare b) x.msgs : Set _) = x.msgs := Set.ext fun m => ⟨fun hm => hm.elim (· ▸ hb) id, .inr⟩
      rw [this]
    · exact .inr ⟨_, _, (step1a ..).mpr ⟨Fin.succ_ne_zero b, fun hm => hb ((h.mem (.prepare b)).mp hm), rfl⟩, after_prepare h b⟩
  | promise a b hm hb => exact .inr ⟨_, _, (step1b ..).mpr ⟨_, (h.mem (.prepare b)).mpr hm, by rwa [h.maxBal, num_lt], rfl⟩, after_promise h hb⟩
  | propose b v Q hn hQ h1 h2 =>
    obtain ⟨Q, S, h1, h2⟩ := (may_propose h b v).mpr ⟨Q, hQ, h1, h2⟩
    exact .inr ⟨_, _, (step2a ..).mpr ⟨Fin.succ_ne_zero b, fun w hw => hn w ((h.mem (.propose b w)).mp hw), v, Q, S, h1, h2, rfl⟩, after_propose h b v⟩
  | accept a b v hm hb => exact .inr ⟨_, _, (step2b ..).mpr ⟨_, v, (h.mem (.propose b v)).mpr hm, by rwa [h.maxBal, num_le], rfl⟩, after_accept h⟩
end

/-! ## The two systems are the same -/

/-- **The same steps**, for every number of acceptors, values and ballots: from two states that say the same, both systems go to states that say the same. By `one`, each state says the same as at most one of the other side. -/
theorem same_steps : (flip (Same (A := A) (V := V) (mb := mb)) ⇒ Set.Rel (flip Same)) (ReflGen (paxos Majority).UnlabelledTr) (ReflGen ((system A V mb).next th)) := by
  refine fun x s h => ⟨?_, ?_⟩
  · rintro y (_ | ⟨μ, hy⟩)
    · exact ⟨s, .refl, h⟩
    · exact (ours_to_veil th h hy).elim (fun e => ⟨s, .refl, e ▸ h⟩) fun ⟨l, t, ht, h'⟩ => ⟨t, .single ⟨l, ht⟩, h'⟩
  · rintro t (_ | ⟨l, ht⟩)
    · exact ⟨x, .refl, h⟩
    · exact let ⟨μ, y, hy, h'⟩ := veil_to_ours th h ht; ⟨y, .single ⟨μ, hy⟩, h'⟩

/-- Veil's state at the start -/
def start : State A V mb := ⟨TSet.empty, fun _ => 0, fun _ => 0, fun _ => none⟩

omit [NeZero A] [NeZero V] in
theorem same_start : Same (start (A := A) (V := V) (mb := mb)) (FastPaxos.init ..) where
  msgs _ := ⟨fun h => absurd h OrdList.mem_empty, fun ⟨_, h, _⟩ => h.elim⟩
  maxBal _ := rfl
  maxVBal _ := rfl
  maxVal _ := rfl
  voted := nofun
  reported := nofun

/-- What the example calls its invariants: `Consistency` and `TypeOK`. -/
abbrev inv (th : Theory A V mb) (s : State A V mb) : Prop := Paxos.Invariants (ρ := Theory A V mb) (σ := State A V mb) (χ := Paxos.FieldAbstractType (Fin A) (Fin V) (MinQuorum (Fin A)) mb (OrdList (PaxosMsg (Fin A) (Fin V) mb)) (OrdList (Fin A)))
  (Fin A) (Fin V) (MinQuorum (Fin A)) mb (OrdList (PaxosMsg (Fin A) (Fin V) mb)) (OrdList (Fin A)) th s

theorem inv_iff : inv th s ↔ (∀ v w, (∃ b, ∃ Q : MinQuorum (Fin A), ∀ a, a ∈ Q → .phase2b a b v ∈ s.msgs) → (∃ b, ∃ Q : MinQuorum (Fin A), ∀ a, a ∈ Q → .phase2b a b w ∈ s.msgs) → v = w) ∧
    ∀ a, s.maxVBal a ≤ s.maxBal a :=
  ⟨fun ⟨h, k⟩ => ⟨fun v w a b => h v w ⟨a, b⟩, k⟩, fun ⟨h, k⟩ => ⟨fun v w ⟨a, b⟩ => h v w a b, k⟩⟩

/-- **The same question.** Veil's second invariant, `TypeOK`, always holds. -/
theorem same_question {x} (h : Same s x) : inv th s ↔ Consistent Majority x := by
  have chosen v : (∃ b, ∃ Q : MinQuorum (Fin A), ∀ a, a ∈ Q → .phase2b a b v ∈ s.msgs) ↔ FastPaxos.Chosen Majority x v := by
    simp only [quorum, FastPaxos.Chosen]
    constructor
    · rintro ⟨b, hQ⟩
      obtain ⟨a, ha⟩ := hQ.some
      obtain ⟨m, hm, e⟩ := (h.msgs _).mp ha
      cases m <;> cases e
      exact ⟨_, _, hQ, fun a ha => (h.mem (.accepted a _ v)).mp ha⟩
    · rintro ⟨b, Q, hQ, h'⟩; exact ⟨b.succ, hQ.mono fun a ha => (h.mem (.accepted a b v)).mpr (h' a ha)⟩
  rw [inv_iff, and_iff_left fun a => ?_]
  · simp only [chosen]; rfl
  · have := h.voted a; rw [h.maxBal, h.maxVBal]
    cases hv : x.vote a with
    | none => exact Fin.zero_le _
    | some c => obtain ⟨b, hb, hc⟩ := this c hv; rw [hb]; exact Fin.succ_le_succ_iff.mpr hc

/-- **So the fast program answers about Veil's Paxos**: `FastPaxos.check` returns the number of states that Veil's own system can reach, and whether both of the example's invariants hold in all of them. -/
theorem check_correct : (system A V mb).Answer th (inv th) (FastPaxos.check A V (mb + 1)) :=
  RelationalTransitionSystem.answer_of_steps (.flip one) (same_steps th) (fun q r => MinQuorum.quorum_intersection q r) ⟨start, rfl⟩ (fun s hs => (init_iff th s).mp hs ▸ same_start)
    (fun _ _ h => (same_question th _ h).symm) (LTS.reflTransGen_unlabelledTr ▸ FastPaxos.check_correct A V (mb + 1))

/-- info: 'VeilPaxos.check_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_correct
/-- info: 'VeilPaxos.same_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same_steps

end VeilPaxos
