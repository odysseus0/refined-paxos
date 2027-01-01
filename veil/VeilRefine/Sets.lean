import Veil

/-! # The sets that Veil's examples use

`OrdList` and `MinQuorum`, by their members. Veil's class `TSet` has no law for `filter`, so a model that filters a set of messages can only be reasoned about for a given kind of set. -/

namespace Veil

section
variable {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α]

theorem OrdList.mem_val {s : OrdList α} {a : α} : a ∈ s ↔ a ∈ s.val := OrdList.sortedContains_iff _ _ s.property

theorem OrdList.ext_mem {s t : OrdList α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t :=
  OrdList.ext (OrdList.sorted_unique s.property t.property fun a => by rw [← mem_val, ← mem_val]; exact h a)

theorem OrdList.mem_filter {s : OrdList α} {p : α → Bool} {a : α} : a ∈ TSet.filter s p ↔ a ∈ s ∧ p a := by
  rw [mem_val, mem_val]; exact List.mem_filter

theorem OrdList.mem_insert {s : OrdList α} {a b : α} : b ∈ TSet.insert a s ↔ b = a ∨ b ∈ s := by
  show TSet.contains _ _ = true ↔ _ ∨ TSet.contains _ _ = true
  by_cases h : b = a
  · subst h; simp [TSet.contains_insert_self]
  · simp [TSet.contains_insert_other _ _ _ h, h]

theorem OrdList.isEmpty_iff {s : OrdList α} : TSet.isEmpty s = true ↔ ∀ a, a ∉ s := by
  simp only [mem_val]; exact List.isEmpty_iff.trans List.eq_nil_iff_forall_not_mem

theorem OrdList.mem_ofList {l : List α} {a : α} : a ∈ (TSet.ofList l : OrdList α) ↔ a ∈ l := mem_val.trans ((OrdList.ofList.inner_spec l).2 a)

theorem OrdList.mem_empty {a : α} : ¬ a ∈ (TSet.empty : OrdList α) := by rw [mem_val]; exact List.not_mem_nil

theorem OrdList.mem_toList {s : OrdList α} {a : α} : a ∈ TSet.toList s ↔ a ∈ s := (TSet.toList_contains_iff a s).symm

theorem OrdList.mem_filterMap {β κ : Type} [TSet β κ] {s : κ} {f : β → Option α} {a : α} : a ∈ (TSet.filterMap s f : OrdList α) ↔ ∃ b ∈ s, f b = some a :=
  mem_ofList.trans (List.mem_filterMap.trans (exists_congr fun b => and_congr_left' (TSet.toList_contains_iff b s).symm))

theorem OrdList.mem_map {β κ : Type} [TSet β κ] {s : κ} {f : β → α} {a : α} : a ∈ (TSet.map s f : OrdList α) ↔ ∃ b ∈ s, f b = a :=
  mem_ofList.trans (List.mem_map.trans (exists_congr fun b => and_congr_left' (TSet.toList_contains_iff b s).symm))

theorem OrdList.insert_empty {a : α} : (TSet.insert a TSet.empty : OrdList α) = TSet.ofList [a] := ext_mem fun b => by simp [mem_insert, mem_empty, mem_ofList]

omit [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α] in
theorem OrdList.mem_union [TSet α (OrdList α)] {s t : OrdList α} {a : α} : a ∈ TSet.union s t ↔ a ∈ s ∨ a ∈ t := by
  show TSet.contains _ _ = true ↔ TSet.contains _ _ = true ∨ TSet.contains _ _ = true
  rw [TSet.contains_union, Bool.or_eq_true]

omit [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α] in
theorem OrdList.mem_diff [TSet α (OrdList α)] {s t : OrdList α} {a : α} : a ∈ TSet.diff s t ↔ a ∈ s ∧ a ∉ t := by
  show TSet.contains _ _ = true ↔ TSet.contains _ _ = true ∧ ¬ TSet.contains _ _ = true
  rw [TSet.contains_diff]; simp

open _root_.OrdList in
theorem OrdList.mem_intersection {s t : OrdList α} {a : α} : a ∈ TSet.intersection s t ↔ a ∈ s ∧ a ∈ t := by
  simp only [mem_val]
  obtain ⟨s, hs⟩ := s; obtain ⟨t, ht⟩ := t
  show a ∈ sortedIntersectNoDup s t ↔ a ∈ s ∧ a ∈ t
  have lt {x y : α} {l : List α} (h : compare x y = .lt) (hl : (y :: l).Pairwise cmpLt) : x ∉ y :: l := fun hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [Std.ReflCmp.compare_self (cmp := compare)] at h; cases h
    · have := Std.TransCmp.lt_trans h (List.rel_of_pairwise_cons hl hx); rw [Std.ReflCmp.compare_self (cmp := compare)] at this; cases this
  induction s, t using sortedIntersectNoDup.induct (α := α) with
  | case1 r => simp [sortedIntersectNoDup]
  | case2 l hl => simp
  | case3 x l y r h ih =>
    have ih := ih hs.of_cons ht
    rw [sortedIntersectNoDup, h]; refine ih.trans ?_; rw [List.mem_cons (a := a) (b := x)]
    exact ⟨fun g => ⟨.inr g.1, g.2⟩, fun g => ⟨g.1.resolve_left fun e => lt h ht (e ▸ g.2), g.2⟩⟩
  | case4 x l y r h ih =>
    obtain rfl := Std.LawfulEqCmp.eq_of_compare h
    have nx {l : List α} (hl : (x :: l).Pairwise cmpLt) : x ∉ l := fun hx => by have := List.rel_of_pairwise_cons hl hx; rw [cmpLt, Std.ReflCmp.compare_self (cmp := compare)] at this; cases this
    have ih := ih hs.of_cons ht.of_cons
    rw [sortedIntersectNoDup, h]; simp only [List.mem_cons]; grind
  | case5 x l y r h ih =>
    have ih := ih hs ht.of_cons
    rw [sortedIntersectNoDup, h]; refine ih.trans ?_; rw [List.mem_cons (a := a) (b := y)]
    exact ⟨fun g => ⟨g.1, .inr g.2⟩, fun g => ⟨g.1, g.2.resolve_left fun e => lt (Std.OrientedCmp.gt_iff_lt.mp h) hs (e ▸ g.1)⟩⟩

/-- Any choice among the members of a list is an `OrdList`. -/
theorem OrdList.exists_mem (l : List α) (p : α → Bool) : ∃ s : OrdList α, ∀ a, a ∈ s ↔ a ∈ l ∧ p a :=
  ⟨TSet.filter (OrdList.ofList l) p, fun a => by rw [mem_filter, mem_val]; exact and_congr_left' ((OrdList.ofList.inner_spec l).2 a)⟩

theorem OrdList.exists_of [Enumeration α] (p : α → Prop) : ∃ s : OrdList α, ∀ a, a ∈ s ↔ p a := by
  classical
  obtain ⟨s, h⟩ := exists_mem (Enumeration.allValues (α := α)) fun a => decide (p a)
  exact ⟨s, fun a => (h a).trans (by simp [Enumeration.complete])⟩
end

section
variable {n : Nat}

theorem BitVecAsFinset.card_eq_countP (s : BitVecAsFinset (Fin n)) : s.card = (List.finRange n).countP fun a => decide (a ∈ s) := by
  rw [BitVecAsFinset.card, BitVec.popCount_eq_countP, ← List.map_coe_finRange_eq_range, List.countP_map]
  refine List.countP_congr fun a _ => ?_
  simp only [Function.comp, decide_eq_true_eq, BitVecAsFinset.mem_iff_getLsbD]; rfl

theorem MinQuorum.countP_eq (Q : MinQuorum (Fin n)) : (List.finRange n).countP (fun a => decide (a ∈ Q)) = n / 2 + 1 :=
  (BitVecAsFinset.card_eq_countP Q.val).symm.trans Q.property

theorem MinQuorum.exists_mem {p : Fin n → Bool} (h : (List.finRange n).countP p = n / 2 + 1) : ∃ Q : MinQuorum (Fin n), ∀ a, a ∈ Q ↔ p a := by
  have key (a : Fin n) : a ∈ (⟨(BitVec.ofBoolListLE ((List.finRange n).map p)).setWidth n⟩ : BitVecAsFinset (Fin n)) ↔ p a := by
    have get (x : BitVec n) : a ∈ (⟨x⟩ : BitVecAsFinset (Fin n)) ↔ x.getLsbD a = true := BitVecAsFinset.mem_iff_getLsbD
    rw [get, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]; simp [List.getD_eq_getElem?_getD]
  refine ⟨⟨_, ?_⟩, key⟩
  rw [BitVecAsFinset.card_eq_countP]
  exact (List.countP_congr fun a _ => by simp only [decide_eq_true_eq, key]).trans h
end

end Veil
