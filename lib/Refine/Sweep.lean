module

public import Refine.Program
public import Flat.Bitmap

@[expose] public section

/-! # A search in one pass, for states that are numbers below `n`

It needs one bit for each number, and the numbers that a step down has found. It is a refinement of [the step on two sets](Search.lean), like `bfs`, in three parts:

1. **The order.** It takes the lowest number that is ahead. Then the two sets follow from the position, the numbers that are marked, and those that are late: `passed`.
2. **The table.** The marked numbers are the bits of a `Bitmap`: `marked`.
3. **The state,** if it isn't a number by itself: `Verdict.refine`, as after any search. -/

namespace Program
open Refinement Refinement.Relation
variable {P : Program UInt64} {next : UInt64 → UInt64 → Prop} {n s : UInt64} {seen : Bitmap} {a new todo late : FlatArray UInt64} {count : Nat} {ok : Bool} {r : Nat × Bool}

/-! ## The program

One pass over all numbers, from the lowest up. A step to a larger number is only a bit, and nothing has to wait. A state that a step finds behind the pass is late: it waits for the end, and `exploreU` goes on from there.
So the order of the numbers decides how fast this is, and never whether it is right. -/

/-- What `sweep` does with the states that its pass has missed. -/
@[specialize] def exploreU (next : UInt64 → Yield UInt64) (safe : UInt64 → Bool) (n : UInt64) (seen : Bitmap) (todo : FlatArray UInt64) (count : Nat) (ok : Bool) :
    Option (Nat × Bool) :=
  if h : 0 < todo.size then
    let s := todo.back h
    let todo := todo.pop
    if s < n then
      if seen.has s then exploreU next safe n seen todo count ok
      else exploreU next safe n (seen.add s) ((next s).run todo) (count + 1) (ok && safe s)
    else none
  else some (count, ok)
partial_fixpoint

/-- `t` is still ahead of the pass at `s`. One comparison for `s ≤ t` and `t < n`. -/
@[inline] def ahead (n s t : UInt64) : Bool := t - s < n - s

theorem ahead_iff {n s t : UInt64} (h : s < n) : ahead n s t = true ↔ s ≤ t ∧ t < n := by
  rw [ahead, decide_eq_true_iff]
  have := t.toNat_lt; have := n.toNat_lt
  rw [UInt64.lt_iff_toNat_lt] at h ⊢
  rw [UInt64.toNat_sub, UInt64.toNat_sub, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  omega

/-- `new` is a buffer that is empty in between. -/
@[specialize] def sweepU (next : UInt64 → Yield UInt64) (safe : UInt64 → Bool) (n s : UInt64) (seen : Bitmap) (new late : FlatArray UInt64) (count : Nat) (ok : Bool) :
    Option (Nat × Bool) :=
  if h : s < n then
    if seen.has s then
      let new := (next s).run new
      let late := new.foldl (fun late t => if ahead n s t || (t < s && seen.has t) then late else late.push t) late
      let seen := new.foldl (fun seen t => if ahead n s t then seen.add t else seen) seen
      sweepU next safe n (s + 1) seen new.clear late (count + 1) (ok && safe s)
    else sweepU next safe n (seen.after s) seen new late count ok
  else exploreU next safe n seen late count ok
termination_by n.toNat - s.toNat
decreasing_by
  · exact Nat.sub_lt_sub_left (UInt64.lt_iff_toNat_lt.mp h) (by rw [Yield.succ_toNat h]; omega)
  · exact Nat.sub_lt_sub_left (UInt64.lt_iff_toNat_lt.mp h) (UInt64.lt_iff_toNat_lt.mp (Bitmap.lt_after h))

/-- **The search for states that are numbers below `n`.** It is fast if most steps lead to a larger number. It gives nothing if it meets a number that is too large. -/
@[inline] def sweep (P : Program UInt64) (n : UInt64) : Option (Nat × Bool) :=
  if n ≤ 137438953408 ∧ P.start < n then sweepU P.next P.safe n 0 (Bitmap.zeros n.toNat |>.add P.start) .empty .empty 0 true else none

/-! ## The order, on sets -/

section
variable {S S' L L' : Set UInt64}

/-- The visited states and the frontier when the pass is at `s`. `S` has the numbers that are marked, and `L` those that are late. What is marked and behind the pass was taken. After the pass `s` is `n`. -/
def passed (s : UInt64) (S L : Set UInt64) : Set UInt64 × Set UInt64 := (S ∪ L, {t | t ∈ S ∧ s ≤ t} ∪ L \ S)

theorem passed_ext {p : Set UInt64 × Set UInt64} (h : ∀ t, (t ∈ S ∨ t ∈ L ↔ t ∈ p.1) ∧ (t ∈ S ∧ s ≤ t ∨ t ∈ L ∧ t ∉ S ↔ t ∈ p.2)) : passed s S L = p :=
  Prod.ext (Set.ext fun t => (h t).1) (Set.ext fun t => (h t).2)

theorem passed_take (hs : s ∈ S) (hn : s < n) (hS : ∀ t, t ∈ S' ↔ t ∈ S ∨ next s t ∧ s ≤ t ∧ t < n)
    (hL : ∀ t, t ∈ L' ↔ t ∈ L ∨ next s t ∧ ¬ (s ≤ t ∧ t < n) ∧ ¬ (t < s ∧ t ∈ S)) : passed (s + 1) S' L' = searchStep next {s} (passed s S L) := passed_ext fun t => by
  have := Yield.lt_succ (i := t) hn
  simp only [passed, searchStep, Set.mem_sdiff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, exists_eq_left, hS, hL]; grind

theorem passed_skip {s' : UInt64} (h : s ≤ s') (hS : ∀ t ∈ S, s ≤ t → s' ≤ t) : passed s' S L = passed s S L := passed_ext fun t => by
  have := hS t; simp only [passed, Set.mem_sdiff, Set.mem_union, Set.mem_setOf_eq]; grind

theorem late_take {L₀ : Set UInt64} (hn : ∀ t ∈ S, t < n) (hs : s < n) (hL : ∀ t, t ∈ L ↔ t = s ∨ t ∈ L₀) (hL' : ∀ t, t ∈ L' ↔ t ∈ L₀ ∨ next s t) : passed n (insert s S) L' = searchStep next {s} (passed n S L) := passed_ext fun t => by
  have := hn t; simp only [passed, searchStep, Set.mem_sdiff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, exists_eq_left, Set.mem_insert_iff, hL, hL']; grind

theorem late_skip (hs : s ∈ S) (hL : ∀ t, t ∈ L ↔ t = s ∨ t ∈ L') : passed n S L' = passed n S L := passed_ext fun t => by
  simp only [passed, Set.mem_sdiff, Set.mem_union, Set.mem_setOf_eq, hL]; grind

end

/-! ## The table, one bit for each number -/

def marked (n : UInt64) (seen : Bitmap) : Set UInt64 := {t | t < n ∧ seen.has t = true}

theorem marked_add {t : UInt64} (h : seen.Room n.toNat) (ht : t < n) : marked n (seen.add t) = insert t (marked n seen) := Set.ext fun j => by
  have := @Bitmap.has_add seen t j n.toNat h (UInt64.lt_iff_toNat_lt.mp ht)
  simp only [marked, Set.mem_setOf_eq, Set.mem_insert_iff, UInt64.lt_iff_toNat_lt] at *; grind

theorem marked_foldl {p : UInt64 → Bool} (hp : ∀ t, p t = true → t < n) (h : seen.Room n.toNat) : let seen' := a.foldl (fun seen t => if p t then seen.add t else seen) seen
    seen'.Room n.toNat ∧ ∀ t, t ∈ marked n seen' ↔ t ∈ marked n seen ∨ t ∈ a ∧ p t = true := by
  simp only [FlatArray.foldl_eq, ← Array.foldl_toList, FlatArray.mem_def, ← Array.mem_toList_iff]
  generalize a.toArray.toList = l
  induction l generalizing seen with
  | nil => simp [h]
  | cons u l ih =>
    rw [List.foldl_cons]
    split
    · next hu => have ⟨h1, h2⟩ := ih (seen := seen.add u) (by simpa using h); exact ⟨h1, fun t => by rw [h2, marked_add h (hp u hu)]; grind⟩
    · next hu => have ⟨h1, h2⟩ := ih h; exact ⟨h1, fun t => by rw [h2]; grind⟩

theorem mem_foldl_push {t : UInt64} {p : UInt64 → Bool} : t ∈ a.foldl (fun b t => if p t then b else b.push t) late ↔ t ∈ late ∨ t ∈ a ∧ p t = false := by
  simp only [FlatArray.foldl_eq, ← Array.foldl_toList, FlatArray.mem_def (a := a), ← Array.mem_toList_iff]
  generalize a.toArray.toList = l
  induction l generalizing late with
  | nil => simp
  | cons u l ih => rw [List.foldl_cons, ih]; split <;> grind

/-! ## Together -/

/-- The pass is at `s`, and `r` is the answer for the states that it has taken. -/
structure Sweeping (P : Program UInt64) (n s : UInt64) (seen : Bitmap) (late : FlatArray UInt64) (r : Nat × Bool) : Prop where
  room : seen.Room n.toNat
  search : Searching P.Next P.safe P.start (passed s (marked n seen) {t | t ∈ late}) r

theorem mem_iff_back_or_pop {a : FlatArray UInt64} {t : UInt64} (h : 0 < a.size) : t ∈ a ↔ t = a.back h ∨ t ∈ a.pop := by
  have h' : a.toArray.size ≠ 0 := by simpa using Nat.pos_iff_ne_zero.mp h
  rw [FlatArray.mem_def, FlatArray.mem_def, FlatArray.back_eq, FlatArray.toArray_pop]
  conv => lhs; rw [Array.eq_push_pop_back!_of_size_ne_zero h']
  rw [Array.mem_push, show a.toArray.back! = a.toArray.back (by omega) by
    rw [Array.back, Array.back!, getElem!_pos a.toArray _ (by omega)]]
  exact or_comm

theorem exploreU_right : ∀ seen todo count ok r, exploreU P.next P.safe n seen todo count ok = some r → Sweeping P n n seen todo (count, ok) →
    Verdict P.Reachable P.Good r ∧ ∀ s, P.Reachable s → s < n := by
  refine exploreU.partial_correctness P.next P.safe n _ ?_
  first | intro rec _ ih seen todo count ok r hr ⟨hm, h⟩ | intro rec ih seen todo count ok r hr ⟨hm, h⟩
  split at hr
  · next hs =>
    have hb := fun t => mem_iff_back_or_pop (t := t) hs
    generalize todo.back hs = s at hr hb
    generalize todo.pop = todo' at hr hb
    dsimp only at hr
    split at hr
    · next hn =>
      split at hr
      · next hh => exact ih _ _ _ _ _ hr ⟨hm, late_skip (S := marked n seen) (L := {t | t ∈ todo}) ⟨hn, hh⟩ hb ▸ h⟩
      · next hh =>
        refine ih _ _ _ _ _ hr ⟨by simpa using hm, ?_⟩
        rw [marked_add hm hn, late_take (next := P.Next) (S := marked n seen) (L := {t | t ∈ todo}) (L' := {t | t ∈ (P.next s).run todo'}) (fun _ h => h.1) hn hb fun t => Yield.mem_run]
        exact h.take (.inr ⟨(hb s).mpr (.inl rfl), fun h => hh h.2⟩)
    · cases hr
  · next hs =>
    have hs : ∀ t, ¬ t ∈ todo := fun t ht => hs (FlatArray.size_pos_of_mem ht)
    cases hr
    have ⟨h1, h2⟩ := h.done fun t => fun h => h.elim (fun h => UInt64.not_lt.mpr h.2 h.1.1) fun h => hs t h.1
    exact ⟨h1, fun t ht => ((h2 ▸ ht : t ∈ (passed n (marked n seen) {t | t ∈ todo}).1)).elim (·.1) fun h => (hs t h).elim⟩

theorem sweepU_right (he : new.size = 0) (h : Sweeping P n s seen late (count, ok)) (hr : sweepU P.next P.safe n s seen new late count ok = some r) :
    Verdict P.Reachable P.Good r ∧ ∀ s, P.Reachable s → s < n := by
  fun_induction sweepU P.next P.safe n s seen new late count ok with
  | case1 s seen new late count ok hs hh new' late' seen' ih =>
    have hm : ∀ t, t ∈ new' ↔ P.Next s t := fun t => by rw [Yield.mem_run]; have := @FlatArray.size_pos_of_mem _ _ new t; grind [Next]
    have ha := fun t => ahead_iff (t := t) hs
    have h1 : seen'.Room n.toNat ∧ ∀ t, t ∈ marked n seen' ↔ _ := marked_foldl (a := new') (fun t ht => ((ha t).mp ht).2) h.room
    have h2 : ∀ t, t ∈ late' ↔ _ := fun t => mem_foldl_push (a := new') (p := fun t => ahead n s t || (t < s && seen.has t))
    simp only [hm] at h1 h2
    refine ih (by simp) ⟨h1.1, ?_⟩ hr
    rw [passed_take (next := P.Next) (S := marked n seen) (L := {t | t ∈ late}) ⟨hs, hh⟩ hs (fun t => by rw [h1.2, ha]) fun t => ?_]
    · exact h.search.take (.inl ⟨⟨hs, hh⟩, UInt64.le_refl s⟩)
    · refine (h2 t).trans ?_
      have := ha t; simp only [marked, Set.mem_setOf_eq]; grind
  | case2 s seen new late count ok hs hh ih =>
    have hno := fun t ht => Bitmap.not_has_of_lt_after (i := s) (j := t) h.room (UInt64.lt_iff_toNat_lt.mp ht)
    have := Bitmap.lt_after (t := seen) hs
    exact ih he ⟨h.room, passed_skip (UInt64.le_of_lt this) (S := marked n seen) (fun t ht => by have := hno t ht.1; have := ht.2; grind) ▸ h.search⟩ hr
  | case3 s seen new late count ok hs =>
    exact exploreU_right _ _ _ _ _ hr ⟨h.room, passed_skip (UInt64.not_lt.mp hs) (S := marked n seen) (fun t ht => by have := ht.1; grind) ▸ h.search⟩

theorem sweep_spec (h : P.sweep n = some r) : Verdict P.Reachable P.Good r ∧ ∀ s, P.Reachable s → s < n := by
  unfold sweep at h
  split at h
  · next hn =>
    have hr := Bitmap.room_zeros (UInt64.le_iff_toNat_le.mp hn.1)
    refine sweepU_right (by simp) ⟨by simpa using hr, ?_⟩ h
    rw [marked_add hr hn.2, passed_ext (p := ({P.start}, {P.start})) fun t => by simp [marked]; grind [Bitmap.has_zeros]]
    exact .init
  · cases h

theorem sweep_verdict {n : UInt64} {r : Nat × Bool} (h : P.sweep n = some r) : Verdict P.Reachable P.Good r := (sweep_spec h).1

/-- If there is an answer, all states that can be reached are below `n`. So a program can check something during the search: where the check fails, `next` gives `n`, and then there is no answer. -/
theorem sweep_below {n : UInt64} {r : Nat × Bool} (h : P.sweep n = some r) {s : UInt64} (hs : P.Reachable s) : s < n := (sweep_spec h).2 s hs

end Program
