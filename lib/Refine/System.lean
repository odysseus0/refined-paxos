module

public import Refine.Relation

@[expose] public section

/-! # Transition systems, with the same notion

A system takes a state to the set of next states. So "the same steps" is `R ⇒ Set.Rel R`, and what follows for a search is one theorem, `Verdict.refine`. -/

namespace Refinement
open Cslib Relator Refinement.Relation
variable {A C σ τ L : Type}

theorem _root_.Refinement.Cslib.LTS.IsBisimulation.symm {l₁ : LTS σ L} {l₂ : LTS τ L} {R : σ → τ → Prop} (h : l₁.IsBisimulation l₂ R) : l₂.IsBisimulation l₁ (flip R) := fun _ _ r μ => (h r μ).symm

/-- What can be reached is the same in Mathlib's words and in CSLib's. -/
theorem _root_.Refinement.Cslib.LTS.reflTransGen_unlabelledTr {State Label : Type} {l : LTS State Label} {s : State} : Relation.ReflTransGen l.UnlabelledTr s = l.CanReach s := funext fun t => propext <| by
  constructor
  · intro h; induction h with
    | refl => exact ⟨[], .refl⟩
    | tail hs ht ih =>
      clear hs; obtain ⟨_, h⟩ := ih
      induction h with
      | refl => exact let ⟨μ, h⟩ := ht; ⟨[μ], .stepL h .refl⟩
      | stepL h _ ih => exact let ⟨_, h'⟩ := ih ht; ⟨_, .stepL h h'⟩
  · rintro ⟨_, h⟩
    suffices ∀ s₁ μs t, l.MTr s₁ μs t → Relation.ReflTransGen l.UnlabelledTr s s₁ → Relation.ReflTransGen l.UnlabelledTr s t from this _ _ _ h .refl
    intro _ _ _ h; induction h with
    | refl => exact id
    | stepL h _ ih => exact fun h' => ih (.tail h' ⟨_, h⟩)

/-- **What can be reached is related, if the steps are.** `ReflTransGen` is a function like others, and this is its rule. -/
theorem rel_reflTransGen {R : σ → τ → Prop} : ((R ⇒ Set.Rel R) ⇒ R ⇒ Set.Rel R) ReflTransGen ReflTransGen := fun _ _ h _ _ r₀ => by
  constructor
  · intro s hs; induction hs with
    | refl => exact ⟨_, .refl, r₀⟩
    | tail _ ht ih => let ⟨_, hb, r⟩ := ih; let ⟨a, ha, r'⟩ := (h r).1 _ ht; exact ⟨a, .tail hb ha, r'⟩
  · intro s hs; induction hs with
    | refl => exact ⟨_, .refl, r₀⟩
    | tail _ ht ih => let ⟨_, hb, r⟩ := ih; let ⟨a, ha, r'⟩ := (h r).2 _ ht; exact ⟨a, .tail hb ha, r'⟩
theorem rel_reflGen {R : σ → τ → Prop} : ((R ⇒ Set.Rel R) ⇒ R ⇒ Set.Rel R) ReflGen ReflGen := fun _ _ h s t r =>
  ⟨fun _ hu => by cases hu with | refl => exact ⟨t, .refl, r⟩ | single hu => exact let ⟨v, hv, r'⟩ := (h r).1 _ hu; ⟨v, .single hv, r'⟩,
   fun _ hu => by cases hu with | refl => exact ⟨s, .refl, r⟩ | single hu => exact let ⟨v, hv, r'⟩ := (h r).2 _ hu; ⟨v, .single hv, r'⟩⟩
theorem rel_unlabelledTr {l₁ : LTS σ L} {l₂ : LTS τ L} {R : σ → τ → Prop} (h : l₁.IsBisimulation l₂ R) : (R ⇒ Set.Rel R) l₁.UnlabelledTr l₂.UnlabelledTr := fun _ _ r =>
  ⟨fun _ ⟨μ, ht⟩ => let ⟨u, hu, r'⟩ := (h r μ).1 _ ht; ⟨u, ⟨μ, hu⟩, r'⟩, fun _ ⟨μ, ht⟩ => let ⟨u, hu, r'⟩ := (h r μ).2 _ ht; ⟨u, ⟨μ, hu⟩, r'⟩⟩

/-- What has the start, and with each state the next ones, has all that can be reached. -/
theorem mem_of_reflTransGen {next : σ → σ → Prop} {X : Set σ} {s₀ : σ} (start : s₀ ∈ X) (closed : ∀ s ∈ X, ∀ t, next s t → t ∈ X) {s : σ} (h : ReflTransGen next s₀ s) : s ∈ X := by
  induction h with
  | refl => exact start
  | tail _ ht ih => exact closed _ ih _ ht

/-! ## What a model checker says: how many states there are, and whether all are good -/

/-- The set has `n` members, and `ok` says whether all of them are good. -/
def Verdict (X Good : Set σ) : Nat × Bool → Prop := fun (n, ok) => X.Finite ∧ X.ncard = n ∧ (ok = true ↔ ∀ s ∈ X, s ∈ Good)

theorem Verdict.of_list {X Good : Set σ} {l : List σ} {ok} (hd : l.Nodup) (hl : ∀ s, s ∈ l ↔ s ∈ X) (hok : ok = true ↔ ∀ s ∈ X, s ∈ Good) : Verdict X Good (l.length, ok) :=
  ⟨⟨l, hl⟩, Set.ncard_eq hd hl, hok⟩

/-- The same with a list, whose length is the number of states. -/
theorem verdict_iff {X Good : Set σ} {n ok} : Verdict X Good (n, ok) ↔ ∃ l : List σ, l.Nodup ∧ (∀ s, s ∈ l ↔ s ∈ X) ∧ n = l.length ∧ (ok = true ↔ ∀ s ∈ X, s ∈ Good) :=
  ⟨fun ⟨hf, hn, h⟩ => let ⟨l, hd, hl⟩ := hf.exists_nodup; ⟨l, hd, hl, hn.symm.trans (Set.ncard_eq hd hl), h⟩, fun ⟨_, hd, hl, hn, h⟩ => hn ▸ .of_list hd hl h⟩

/-- One more member, and the answer with it. -/
theorem Verdict.insert {X Y : Set σ} {n ok} {good : σ → Bool} {s : σ} (h : Verdict X (good · = true) (n, ok)) (hs : s ∉ X) (hY : ∀ t, t ∈ Y ↔ t ∈ X ∨ t = s) :
    Verdict Y (good · = true) (n + 1, ok && good s) := by
  obtain ⟨l, hd, hl, rfl, hok⟩ := verdict_iff.mp h
  refine verdict_iff.mpr ⟨s :: l, List.nodup_cons.mpr ⟨fun h => hs ((hl s).mp h), hd⟩, fun t => ?_, rfl, ?_⟩
  · rw [List.mem_cons, hl, hY, or_comm]
  · rw [Bool.and_eq_true, hok]
    exact ⟨fun ⟨h, h'⟩ t ht => ((hY t).mp ht).elim (h t) (· ▸ h'), fun h => ⟨fun t ht => h t ((hY t).mpr (.inl ht)), h s ((hY s).mpr (.inr rfl))⟩⟩

/-- Sets of the same size, if each value has one packed form. -/
theorem ncard_rel {R : C → A → Prop} (one : BiUnique R) {X Y} (h : Set.Rel R X Y) (hf : X.Finite) : Y.Finite ∧ Y.ncard = X.ncard := by
  classical
  obtain ⟨l, hd, hl⟩ := hf.exists_nodup
  have : ∀ l : List C, l.Nodup → (∀ c ∈ l, c ∈ X) → ∃ k : List A, k.Nodup ∧ k.length = l.length ∧ ∀ a, a ∈ k ↔ ∃ c ∈ l, R c a := by
    intro l; induction l with
    | nil => exact fun _ _ => ⟨[], by simp⟩
    | cons c l ih =>
      intro hd hX
      have ⟨hc, hd⟩ := List.nodup_cons.mp hd
      obtain ⟨k, h1, h2, h3⟩ := ih hd fun c h => hX c (.tail _ h)
      obtain ⟨a, _, r⟩ := h.1 c (hX c (.head _))
      refine ⟨a :: k, List.nodup_cons.mpr ⟨fun hk => ?_, h1⟩, by simp [h2], fun b => ?_⟩
      · obtain ⟨c', hc', r'⟩ := (h3 a).mp hk; exact hc (one.1 r r' ▸ hc')
      · have := @one.2 c a b r; grind
  obtain ⟨k, h1, h2, h3⟩ := this l hd fun c h => (hl c).mp h
  have hk a : a ∈ k ↔ a ∈ Y := (h3 a).trans
    ⟨fun ⟨c, hc, r⟩ => let ⟨_, ha', r'⟩ := h.1 c ((hl c).mp hc); one.2 r r' ▸ ha', fun ha => let ⟨c, hc, r⟩ := h.2 a ha; ⟨c, (hl c).mpr hc, r⟩⟩
  exact ⟨⟨k, hk⟩, by rw [Set.ncard_eq h1 hk, Set.ncard_eq hd hl, h2]⟩

theorem Verdict.of_rel {R : C → A → Prop} (one : BiUnique R) {X Y} (h : Set.Rel R X Y) {G G'} (good : (R ⇒ Iff) G G') {r} : Verdict X G r → Verdict Y G' r := fun ⟨hf, hn, hok⟩ =>
  let ⟨hf', hn'⟩ := ncard_rel one h hf
  ⟨hf', hn'.trans hn, hok.trans ⟨fun H a ha => let ⟨c, hc, r⟩ := h.2 a ha; (good r).mp (H c hc), fun H c hc => let ⟨a, ha, r⟩ := h.1 c hc; (good r).mpr (H a ha)⟩⟩

/-- **A search on packed states gives the answer about the values,** if related states take related steps. A step that changes nothing doesn't count, hence `ReflGen`. -/
theorem Verdict.refine {f : σ → σ → Prop} {g : τ → τ → Prop} {R : σ → τ → Prop} (one : BiUnique R) (steps : (R ⇒ Set.Rel R) (ReflGen f) (ReflGen g)) {s t} (start : R s t)
    {G : Set σ} {G' : Set τ} (good : (R ⇒ Iff) G G') {r} (h : Verdict (ReflTransGen f s) G r) : Verdict (ReflTransGen g t) G' r :=
  .of_rel one (reflTransGen_reflGen (r := f) ▸ reflTransGen_reflGen (r := g) ▸ rel_reflTransGen steps start) good h

end Refinement
