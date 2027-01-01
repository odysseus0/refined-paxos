import Paxos.Protocol

/-! # First idea: a state is what has happened

Which ballots were opened, who promised and voted in which ballot, and what was proposed. All other parts of a state follow from that, so a step only adds one fact. -/

namespace FastPaxos
open Refinement Cslib Relator

inductive Fact (A V B : Nat)
  | opened   (b : Fin B)
  | promised (a : Fin A) (b : Fin B)
  | proposed (b : Fin B) (v : Fin V)
  | voted    (a : Fin A) (b : Fin B)

variable {A V B : Nat}

/-- What a step makes true. -/
def Action.fact : Action (Fin A) (Fin V) (Fin B) → Fact A V B
  | .prepare b => .opened b
  | .promise a b => .promised a b
  | .propose b v => .proposed b v
  | .accept a b _ => .voted a b

def Message.fact : Message (Fin A) (Fin V) (Fin B) → Fact A V B
  | .prepare b => .opened b
  | .promise a b _ => .promised a b
  | .propose b v => .proposed b v
  | .accepted a b _ => .voted a b

section
variable (F : Set (Fact A V B))

/-- `a` has done nothing in ballot `n` or above. -/
def Idle (a : Fin A) (n : Nat) : Prop := ∀ c : Fin B, n ≤ c → .promised a c ∉ F ∧ .voted a c ∉ F

/-- `a` promised ballot `b`, and hasn't voted from ballot `n` up to there. -/
def Free (b : Fin B) (n : Nat) (a : Fin A) : Prop := .promised a b ∈ F ∧ ∀ c < b, n ≤ c → .voted a c ∉ F

/-- When a step can happen. For a proposal no quorum is searched: if there is a good one, then all acceptors that fit are one. -/
def Can : Action (Fin A) (Fin V) (Fin B) → Prop
  | .prepare _ => True
  | .promise a b => .opened b ∈ F ∧ Idle F a b
  | .propose b v => (∀ w, .proposed b w ∉ F) ∧
      (Majority (Free F b 0) ∨ ∃ c < b, .proposed c v ∈ F ∧ Majority (Free F b (c + 1)) ∧ ∃ a, Free F b (c + 1) a ∧ .voted a c ∈ F)
  | .accept a b v => .proposed b v ∈ F ∧ Idle F a (b + 1)

/-- Two ballots with a majority of votes have the same value. -/
def Safe : Prop := ∀ b c, Majority (fun a => .voted a b ∈ F) → Majority (fun a => .voted a c ∈ F) → ∃ v, .proposed b v ∈ F ∧ .proposed c v ∈ F
end

def facts (A V B : Nat) : LTS (Set (Fact A V B)) (Action (Fin A) (Fin V) (Fin B)) := ⟨fun F μ F' => Can F μ ∧ F' = insert μ.fact F⟩

/-! ## All else follows -/

/-- `x` is the one with `p` that has the highest ballot, or nothing if there is none. -/
def Last {α : Type} (ballot : α → Fin B) (p : α → Prop) : Option α → Prop
  | none => ∀ x, ¬ p x
  | some x => p x ∧ ∀ y, p y → ballot y ≤ ballot x

/-- `a` voted for `x.2` in ballot `x.1`. -/
def Vote (F : Set (Fact A V B)) (a : Fin A) (x : Fin B × Fin V) : Prop := .voted a x.1 ∈ F ∧ .proposed x.1 x.2 ∈ F

/-- What a message says besides its fact is right. -/
def Right (F : Set (Fact A V B)) : Message (Fin A) (Fin V) (Fin B) → Prop
  | .promise a b last => Last (·.1) (fun x => x.1 < b ∧ Vote F a x) last
  | .accepted _ b v => .proposed b v ∈ F
  | _ => True

/-- `s` is the state in which the facts `F` have happened. -/
structure Tells (s : State (Fin A) (Fin V) (Fin B)) (F : Set (Fact A V B)) : Prop where
  msgs m : m ∈ s.msgs ↔ m.fact ∈ F ∧ Right F m
  maxBal a : Last id (fun b => .promised a b ∈ F ∨ .voted a b ∈ F) (s.maxBal a)
  vote a : Last (·.1) (Vote F a) (s.vote a)
  /-- a ballot has one proposal, and it comes before the votes -/
  one b v w : .proposed b v ∈ F → .proposed b w ∈ F → v = w
  first a b : .voted a b ∈ F → ∃ v, .proposed b v ∈ F

section
variable {α : Type} {ballot : α → Fin B} {p : α → Prop}

theorem Last.unique (one : ∀ x y, p x → p y → ballot x = ballot y → x = y) {l l'} (h : Last ballot p l) (h' : Last ballot p l') : l = l' := by
  cases l <;> cases l' <;> simp only [Last] at h h' <;> grind

theorem Last.below {l} (h : Last ballot p l) {n : Nat} : (∀ x ∈ l, ballot x < n) ↔ ∀ x, p x → ballot x < n := by
  cases l <;> simp only [Last, Option.mem_def, reduceCtorEq, Option.some.injEq] at h ⊢ <;> grind

theorem exists_last (ballot : α → Fin B) (p : α → Prop) : ∃ l, Last ballot p l := by
  have : ∀ n : Nat, (∀ x, p x → ballot x < n) → ∃ l, Last ballot p l := by
    intro n; induction n with
    | zero => exact fun h => ⟨none, fun x hx => absurd (h x hx) (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro h
      by_cases hc : ∃ x, p x ∧ ballot x = n
      · obtain ⟨x, hx, e⟩ := hc; exact ⟨some x, hx, fun y hy => by have := h y hy; omega⟩
      · exact ih fun x hx => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h x hx)) fun e => hc ⟨x, hx, e⟩
  exact this B fun x _ => (ballot x).isLt
end

theorem right_one {F : Set (Fact A V B)} (first : ∀ a b, .voted a b ∈ F → ∃ v, .proposed b v ∈ F) (f) (hf : f ∈ F) : ∃ m, m.fact = f ∧ Right F m := by
  cases f with
  | opened b => exact ⟨.prepare b, rfl, trivial⟩
  | promised a b => obtain ⟨l, hl⟩ := exists_last _ _; exact ⟨.promise a b l, rfl, hl⟩
  | proposed b v => exact ⟨.propose b v, rfl, trivial⟩
  | voted a b => obtain ⟨v, hv⟩ := first a b hf; exact ⟨.accepted a b v, rfl, hv⟩

variable {s : State (Fin A) (Fin V) (Fin B)} {F : Set (Fact A V B)}

theorem Tells.vote_one (h : Tells s F) (a) : ∀ x y, Vote F a x → Vote F a y → x.1 = y.1 → x = y := by
  rintro ⟨b, v⟩ ⟨_, w⟩ ⟨_, hx⟩ ⟨_, hy⟩ rfl; exact congrArg _ (h.one b v w hx hy)

theorem Tells.mem (h : Tells s F) (f) : f ∈ F ↔ ∃ m ∈ s.msgs, m.fact = f :=
  ⟨fun hf => let ⟨m, e, hm⟩ := right_one h.first f hf; ⟨m, (h.msgs m).mpr ⟨e ▸ hf, hm⟩, e⟩, fun ⟨m, hm, e⟩ => e ▸ ((h.msgs m).mp hm).1⟩

theorem Tells.biUnique : BiUnique (Tells (A := A) (V := V) (B := B)) := by
  constructor
  · rintro ⟨m, x, y⟩ ⟨m', x', y'⟩ F h h'
    obtain rfl : m = m' := Set.ext fun m => (h.msgs m).trans (h'.msgs m).symm
    obtain rfl : x = x' := funext fun a => (h.maxBal a).unique (fun _ _ _ _ e => e) (h'.maxBal a)
    obtain rfl : y = y' := funext fun a => (h.vote a).unique (h.vote_one a) (h'.vote a)
    rfl
  · exact fun s F F' h h' => Set.ext fun f => (h.mem f).trans (h'.mem f).symm

/-! ## So every step adds one fact -/

theorem Tells.idle (h : Tells s F) {a} {n : Nat} : (∀ c ∈ s.maxBal a, c < n) ↔ Idle F a n :=
  (h.maxBal a).below.trans (by simp only [Idle, id]; grind)

/-- Sending `m`: the other messages stay right, and among those for the new fact only `m` is. -/
theorem Tells.send (h : Tells s F) (m) (old : ∀ k, k.fact ∈ F → (Right (insert m.fact F) k ↔ Right F k)) (new : ∀ k, k.fact = m.fact → (Right (insert m.fact F) k ↔ k = m)) (k) :
    k ∈ (insert m s.msgs : Set _) ↔ k.fact ∈ (insert m.fact F : Set _) ∧ Right (insert m.fact F) k := by
  have := h.msgs k; have := old k; have := new k; simp only [Set.mem_insert_iff]; grind

/-- The votes stay, unless the new fact is one. -/
theorem vote_insert {f : Fact A V B} (h : ∀ a x, Vote (insert f F) a x → Vote F a x) : Vote (insert f F) = Vote F :=
  funext fun a => funext fun x => propext ⟨h a x, fun ⟨h, h'⟩ => ⟨.inr h, .inr h'⟩⟩

theorem Tells.prepared (h : Tells s F) (b) : Tells { s with msgs := insert (.prepare b) s.msgs } (insert (.opened b) F) := by
  have hv : Vote (insert (.opened b) F) = Vote F := vote_insert (by simp [Vote])
  have ⟨_, h2, h3, h4, h5⟩ := h
  refine ⟨h.send (.prepare b) (fun k _ => ?_) fun k => ?_, ?_, ?_, ?_, ?_⟩ <;> (try cases k) <;> simp_all [Right, Message.fact] <;> assumption

theorem Tells.promised (h : Tells s F) {a} {b : Fin B} (hi : Idle F a b) :
    Tells { s with msgs := insert (.promise a b (s.vote a)) s.msgs, maxBal := set s.maxBal a (some b) } (insert (.promised a b) F) := by
  have hv : Vote (insert (.promised a b) F) = Vote F := vote_insert (by simp [Vote])
  have ⟨_, h2, h3, h4, h5⟩ := h
  refine ⟨h.send (.promise a b (s.vote a)) (fun k _ => ?_) fun k => ?_, ?_, ?_, ?_, ?_⟩ <;> (try cases k) <;> simp_all [Right, Message.fact]
  · rename_i a b _ _; rintro rfl rfl
    rw [show (fun x => x.1 < b ∧ Vote F a x) = Vote F a from funext fun x => propext (and_iff_right_of_imp fun h => Nat.lt_of_not_le fun hb => (hi _ hb).2 h.1)]
    exact ⟨fun h' => h'.unique (h.vote_one a) (h3 a), fun e => e ▸ h3 a⟩
  · intro a'; have := h2 a'; simp only [set, Idle] at hi ⊢; split <;> simp_all [Last] <;> grind
  · assumption
  · assumption

theorem Tells.proposed (h : Tells s F) {b v} (hn : ∀ w, .proposed b w ∉ F) : Tells { s with msgs := insert (.propose b v) s.msgs } (insert (.proposed b v) F) := by
  have hv : Vote (insert (.proposed b v) F) = Vote F := vote_insert fun a x => by have := h.first a x.1; simp only [Vote]; grind
  have ⟨_, h2, h3, h4, h5⟩ := h
  refine ⟨h.send (.propose b v) (fun k _ => ?_) fun k => ?_, ?_, ?_, ?_, ?_⟩ <;> (try cases k) <;> simp_all [Right, Message.fact]
  all_goals grind

theorem Tells.accept (h : Tells s F) {a} {b : Fin B} {v} (hp : .proposed b v ∈ F) (hi : Idle F a (b + 1)) :
    Tells { msgs := insert (.accepted a b v) s.msgs, maxBal := set s.maxBal a (some b), vote := set s.vote a (some (b, v)) } (insert (.voted a b) F) := by
  have hv a' x : Vote (insert (.voted a b) F) a' x ↔ a' = a ∧ x = (b, v) ∨ Vote F a' x := by
    have := h.one b; obtain ⟨c, w⟩ := x; simp only [Vote]; grind
  have ⟨_, h2, h3, h4, h5⟩ := h
  refine ⟨h.send (.accepted a b v) (fun k _ => ?_) fun k => ?_, ?_, ?_, ?_, ?_⟩ <;> (try cases k) <;> simp_all [Right, Message.fact]
  · rename_i a' c _ _ _
    rw [show (fun x : Fin B × Fin V => x.1 < c ∧ (a' = a ∧ x.1 = b ∧ x.2 = v ∨ Vote F a' (x.1, x.2))) = fun x => x.1 < c ∧ Vote F a' x from funext fun x => propext (by have := hi c; grind)]
  · rintro rfl rfl; exact ⟨fun h => h4 _ _ _ h hp, fun e => e ▸ hp⟩
  · intro a'; have := h2 a'; simp only [set, Idle] at hi ⊢; split <;> simp_all [Last] <;> grind
  · intro a'; have := h3 a'; simp only [set, Idle] at hi ⊢; split <;> simp_all [Last, Vote] <;> grind
  · assumption
  · grind

/-! ## The best quorum is everyone who fits -/

theorem Majority.mono {n : Nat} {Q R : Set (Fin n)} (h : Majority Q) (hq : ∀ a ∈ Q, a ∈ R) : Majority R :=
  Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left 2 (List.countP_mono_left fun a _ ha => by simp at ha ⊢; exact hq a ha))

theorem Majority.some {n : Nat} {Q : Set (Fin n)} (h : Majority Q) : ∃ a, a ∈ Q := by
  classical
  obtain ⟨a, _, ha⟩ := List.countP_pos_iff.mp (show 0 < (List.finRange n).countP (· ∈ Q) by simp only [Majority] at h; omega)
  exact ⟨a, of_decide_eq_true ha⟩

/-- Those whose promise for `b` reports no vote from ballot `n` on. -/
theorem Tells.free (h : Tells s F) {a b} {n : Nat} : Free F b n a ↔ ∃ l, .promise a b l ∈ s.msgs ∧ ∀ x ∈ l, x.1 < n := by
  simp only [h.msgs, Message.fact, Right, Free]
  constructor
  · rintro ⟨hp, hn⟩
    obtain ⟨l, hl⟩ := exists_last (·.1) fun x => x.1 < b ∧ Vote F a x
    exact ⟨l, ⟨hp, hl⟩, hl.below.mpr fun x hx => Nat.lt_of_not_le fun hc => hn _ hx.1 hc hx.2.1⟩
  · rintro ⟨l, ⟨hp, hl⟩, hn⟩
    refine ⟨hp, fun c hc hle hv => ?_⟩
    obtain ⟨v, hv'⟩ := h.first a c hv
    exact Nat.not_le_of_lt (hl.below.mp hn (c, v) ⟨hc, hv, hv'⟩) hle

theorem Tells.quorum (h : Tells s F) {b v} :
    (∃ Q, Majority Q ∧ (∀ a ∈ Q, ∃ last, .promise a b last ∈ s.msgs) ∧ ((∀ c w, ¬ Reported s Q b c w) ∨ ∃ c, Reported s Q b c v ∧ ∀ c' w, Reported s Q b c' w → c' ≤ c)) ↔
    (Majority (Free F b 0) ∨ ∃ c < b, .proposed c v ∈ F ∧ Majority (Free F b (c + 1)) ∧ ∃ a, Free F b (c + 1) a ∧ .voted a c ∈ F) := by
  have right {a c w} (hr : .promise a b (some (c, w)) ∈ s.msgs) : c < b ∧ Vote F a (c, w) :=
    (show Last (·.1) (fun x => x.1 < b ∧ Vote F a x) (some (c, w)) from ((h.msgs (.promise a b (some (c, w)))).mp hr).2).1
  have all {n a} (ha : Free F b n a) : ∃ l, .promise a b l ∈ s.msgs := (h.free.mp ha).imp fun _ => And.left
  constructor
  · rintro ⟨Q, hQ, hp, hn | ⟨c, ⟨a, ha, hc⟩, hm⟩⟩
    · exact .inl (hQ.mono fun a ha => let ⟨l, hl⟩ := hp a ha; h.free.mpr ⟨l, hl, fun x hx => absurd ⟨a, ha, hx ▸ hl⟩ (hn x.1 x.2)⟩)
    · have fits a (ha : a ∈ Q) : Free F b (c + 1) a := let ⟨l, hl⟩ := hp a ha; h.free.mpr ⟨l, hl, fun x hx => Nat.lt_succ_of_le (hm x.1 x.2 ⟨a, ha, hx ▸ hl⟩)⟩
      exact .inr ⟨c, (right hc).1, (right hc).2.2, hQ.mono fits, a, fits a ha, (right hc).2.1⟩
  · rintro (hQ | ⟨c, hc, hv, hQ, a, ha, hac⟩)
    · exact ⟨_, hQ, fun a => all, .inl fun c w ⟨a, ha, hr⟩ => ha.2 c (right hr).1 (Nat.zero_le _) (right hr).2.1⟩
    · have top {a d} (ha : Free F b (c + 1) a) (hd : d < b) (hv : .voted a d ∈ F) : d ≤ c := Nat.le_of_not_lt fun hl => ha.2 d hd hl hv
      exact ⟨_, hQ, fun a => all, .inr ⟨c, ⟨a, ha, (h.msgs _).mpr ⟨ha.1, ⟨hc, hac, hv⟩, fun x hx => top ha hx.1 hx.2.1⟩⟩, fun d w ⟨a, ha, hr⟩ => top ha (right hr).1 (right hr).2.1⟩⟩

/-! ## The result of this part -/

/-- **Paxos and the system of the facts have the same steps.** -/
theorem facts_same : (paxos Majority).IsBisimulation (facts A V B) Tells := by
  intro s F h μ
  have opened b : .prepare b ∈ s.msgs ↔ .opened b ∈ F := (h.msgs _).trans (and_iff_left trivial)
  have proposed b v : .propose b v ∈ s.msgs ↔ .proposed b v ∈ F := (h.msgs _).trans (and_iff_left trivial)
  have le {a} {b : Fin B} : (∀ c ∈ s.maxBal a, c ≤ b) ↔ Idle F a (b + 1) := .trans (by simp only [Nat.lt_succ_iff, Fin.le_def]) h.idle
  constructor
  · rintro s' (⟨b⟩ | ⟨a, b, hb, hi⟩ | ⟨b, v, Q, hn, hq⟩ | ⟨a, b, v, hp, hi⟩)
    · exact ⟨_, ⟨trivial, rfl⟩, h.prepared b⟩
    · exact ⟨_, ⟨⟨(opened b).mp hb, h.idle.mp hi⟩, rfl⟩, h.promised (h.idle.mp hi)⟩
    · have hn w := mt (proposed b w).mpr (hn w); exact ⟨_, ⟨⟨hn, h.quorum.mp ⟨Q, hq, ‹_›, ‹_›⟩⟩, rfl⟩, h.proposed hn⟩
    · have hp := (proposed b v).mp hp; exact ⟨_, ⟨⟨hp, le.mp hi⟩, rfl⟩, h.accept hp (le.mp hi)⟩
  · rintro _ ⟨hc, rfl⟩
    cases μ with
    | prepare b => exact ⟨_, .prepare b, h.prepared b⟩
    | promise a b => exact ⟨_, .promise a b ((opened b).mpr hc.1) (h.idle.mpr hc.2), h.promised hc.2⟩
    | propose b v => obtain ⟨Q, h1, h2, h3⟩ := h.quorum.mpr hc.2; exact ⟨_, .propose b v Q (fun w => mt (proposed b w).mp (hc.1 w)) h1 h2 h3, h.proposed hc.1⟩
    | accept a b v => exact ⟨_, .accept a b v ((proposed b v).mpr hc.1) (le.mpr hc.2), h.accept hc.1 hc.2⟩

theorem facts_start : Tells (init (Fin A) (Fin V) (Fin B)) ∅ := by constructor <;> simp [init, Vote, Last]

theorem Tells.safe (h : Tells s F) : Consistent Majority s ↔ Safe F := by
  have chosen v : Chosen Majority s v ↔ ∃ b, Majority (fun a => .voted a b ∈ F) ∧ .proposed b v ∈ F := by
    simp only [Chosen, h.msgs, Message.fact, Right]
    constructor
    · rintro ⟨b, Q, hQ, h'⟩; have ⟨a, ha⟩ := hQ.some; exact ⟨b, hQ.mono fun a ha => (h' a ha).1, (h' a ha).2⟩
    · rintro ⟨b, hQ, hv⟩; exact ⟨b, _, hQ, fun a ha => ⟨ha, hv⟩⟩
  have value {b} (hb : Majority fun a => .voted a b ∈ F) : ∃ v, .proposed b v ∈ F := let ⟨a, ha⟩ := hb.some; h.first a b ha
  simp only [Consistent, chosen, Safe]
  constructor
  · intro H b c hb hc
    have ⟨v, hv⟩ := value hb; have ⟨w, hw⟩ := value hc
    exact ⟨v, hv, H v w ⟨b, hb, hv⟩ ⟨c, hc, hw⟩ ▸ hw⟩
  · rintro H v w ⟨b, hb, hv⟩ ⟨c, hc, hw⟩
    obtain ⟨x, h1, h2⟩ := H b c hb hc; exact (h.one _ _ _ hv h1).trans (h.one _ _ _ h2 hw)

end FastPaxos
