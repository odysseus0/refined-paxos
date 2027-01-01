module

public import Bits.Places

@[expose] public section

/-! # Small sets inside a record

`PackedSet α` is a set of values of a type that has at most 64 of them, such as `Fin 5` or an enumeration. It is one word, so it can be a field of a record that is stored flat. -/

/-- There are at most 64 values. `Fin n`, `UFin n`, `Bool` and enumerations have this. -/
class Bits.Dense (α : Type) [Bits α] extends Bits.Ranked α where
  card_le : card ≤ 64

namespace Bits.Dense

@[inline] instance {n : Nat} [NeZero n] [Small n] [h : Same (Nat.ble n 64) true] : Dense (UFin n) := ⟨Nat.le_of_ble_eq_true h.out⟩
@[inline] instance {n : Nat} [NeZero n] [Small n] [h : Same (Nat.ble n 64) true] : Dense (Fin n) := ⟨Nat.le_of_ble_eq_true h.out⟩
@[inline] instance : Dense Bool := ⟨by decide⟩

end Bits.Dense

/-- A set of values of `α`, one bit for each value. The interface is that of `Std.HashSet α`, and a loop visits the elements in the order of their numbers. -/
structure PackedSet (α : Type) [Bits α] [Bits.Dense α] where
  word : UInt64
  isLt : word.toNat < 2 ^ Bits.Ranked.card α

namespace PackedSet

open Bits

variable {α : Type} [Bits α] [Dense α]

theorem ext_word {s t : PackedSet α} (h : s.word = t.word) : s = t := by cases s; cases t; cases h; rfl

/-- The word with the bit of `x`. -/
@[inline] def bit (x : α) : UInt64 := 1 <<< toWord x

theorem toWord_lt_64 (x : α) : (toWord x).toNat < 64 := Nat.lt_of_lt_of_le (Ranked.toWord_lt_card x) (Dense.card_le (α := α))

theorem testBit_bit {x : α} {i : Nat} : (bit x).toNat.testBit i = decide (i = (toWord x).toNat) := by
  have := toWord_lt_64 x
  rw [bit, testBit_shlU this, UInt64.toNat_one, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_iff, Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

@[inline] def contains (s : PackedSet α) (x : α) : Bool := s.word &&& bit x != 0

theorem contains_iff {s : PackedSet α} {x : α} : s.contains x = s.word.toNat.testBit (toWord x).toNat := by
  rw [contains, Bool.eq_iff_iff, bne_iff_ne]
  constructor
  · intro h
    refine Decidable.byContradiction fun h' => h (Bits.ext fun i _ => ?_)
    rw [UInt64.toNat_and, Nat.testBit_and, testBit_bit]
    by_cases e : i = (toWord x).toNat
    · subst e; simp [h']
    · simp [e]
  · intro h e
    have := congrArg (fun w : UInt64 => w.toNat.testBit (toWord x).toNat) e
    rw [UInt64.toNat_and, Nat.testBit_and, testBit_bit, h] at this
    simp at this

instance : Membership α (PackedSet α) := ⟨fun s x => s.contains x = true⟩
@[inline] instance (x : α) (s : PackedSet α) : Decidable (x ∈ s) := inferInstanceAs (Decidable (s.contains x = true))

@[simp, grind =] theorem contains_eq_true {s : PackedSet α} {x : α} : s.contains x = true ↔ x ∈ s := Iff.rfl

theorem mem_iff {s : PackedSet α} {x : α} : x ∈ s ↔ s.word.toNat.testBit (toWord x).toNat = true := by rw [← contains_eq_true, contains_iff]

/-- Two sets with the same elements are equal. -/
theorem ext {s t : PackedSet α} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  refine ext_word (Bits.ext fun i hi => ?_)
  by_cases hc : i < Ranked.card α
  · have e : (UInt64.ofNat i).toNat = i := toNat_small (by omega)
    have := h (ofWord (UInt64.ofNat i))
    rw [mem_iff, mem_iff, Ranked.toWord_ofWord _ (by rw [e]; exact hc), e] at this
    exact Bool.eq_iff_iff.mpr this
  · rw [testBit_of_lt s.isLt (by omega), testBit_of_lt t.isLt (by omega)]

@[inline] instance : EmptyCollection (PackedSet α) := ⟨⟨0, by simpa using Nat.two_pow_pos _⟩⟩
@[inline] instance : Inhabited (PackedSet α) := ⟨∅⟩

@[simp, grind =] theorem not_mem_empty {x : α} : (x ∈ (∅ : PackedSet α)) = False := by
  rw [mem_iff]; show ((0 : UInt64).toNat.testBit _ = true) = False; simp

@[inline] def isEmpty (s : PackedSet α) : Bool := s.word == 0

@[grind =] theorem isEmpty_iff {s : PackedSet α} : s.isEmpty = true ↔ ∀ x, ¬ x ∈ s := by
  rw [isEmpty, beq_iff_eq]
  constructor
  · intro h x; rw [mem_iff, h]; simp
  · intro h; exact congrArg word (ext (t := ∅) fun x => by simp [h x])

/-- A set made of a word that has no bits past the last value. -/
theorem lt_card {w : UInt64} (h : ∀ i, Ranked.card α ≤ i → w.toNat.testBit i = false) : w.toNat < 2 ^ Ranked.card α := lt_of_testBit h

@[inline] def insert (s : PackedSet α) (x : α) : PackedSet α := ⟨s.word ||| bit x, lt_card fun i hi => by
  have := Ranked.toWord_lt_card x
  rw [UInt64.toNat_or, Nat.testBit_or, testBit_of_lt s.isLt hi, testBit_bit]; simp; omega⟩

@[inline] def union (s t : PackedSet α) : PackedSet α := ⟨s.word ||| t.word, lt_card fun i hi => by
  rw [UInt64.toNat_or, Nat.testBit_or, testBit_of_lt s.isLt hi, testBit_of_lt t.isLt hi]; rfl⟩

@[inline] def inter (s t : PackedSet α) : PackedSet α := ⟨s.word &&& t.word, lt_card fun i hi => by
  rw [UInt64.toNat_and, Nat.testBit_and, testBit_of_lt s.isLt hi]; rfl⟩

@[inline] def diff (s t : PackedSet α) : PackedSet α := ⟨s.word &&& ~~~t.word, lt_card fun i hi => by
  rw [UInt64.toNat_and, Nat.testBit_and, testBit_of_lt s.isLt hi]; rfl⟩

@[inline] def erase (s : PackedSet α) (x : α) : PackedSet α := ⟨s.word &&& ~~~bit x, lt_card fun i hi => by
  rw [UInt64.toNat_and, Nat.testBit_and, testBit_of_lt s.isLt hi]; rfl⟩

@[inline] instance : Union (PackedSet α) := ⟨union⟩
@[inline] instance : Inter (PackedSet α) := ⟨inter⟩
@[inline] instance : SDiff (PackedSet α) := ⟨diff⟩
@[inline] instance : Singleton α (PackedSet α) := ⟨fun x => insert ∅ x⟩
@[inline] instance : Insert α (PackedSet α) := ⟨fun x s => s.insert x⟩

omit [Dense α] in
theorem toWord_inj {x y : α} (h : (toWord x).toNat = (toWord y).toNat) : x = y := by
  rw [← ofWord_toWord x, ← ofWord_toWord y, UInt64.toNat_inj.mp h]

@[simp, grind =] theorem mem_insert {s : PackedSet α} {x y : α} : y ∈ s.insert x ↔ y = x ∨ y ∈ s := by
  rw [mem_iff, mem_iff, insert, UInt64.toNat_or, Nat.testBit_or, testBit_bit]
  simp only [Bool.or_eq_true, decide_eq_true_iff]
  constructor
  · rintro (h | h)
    · exact .inr h
    · exact .inl (toWord_inj h)
  · rintro (rfl | h)
    · exact .inr rfl
    · exact .inl h

@[simp, grind =] theorem mem_union {s t : PackedSet α} {x : α} : x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t := by
  rw [mem_iff, mem_iff, mem_iff, show (s ∪ t).word = s.word ||| t.word from rfl, UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_true]

@[simp, grind =] theorem mem_inter {s t : PackedSet α} {x : α} : x ∈ s ∩ t ↔ x ∈ s ∧ x ∈ t := by
  rw [mem_iff, mem_iff, mem_iff, show (s ∩ t).word = s.word &&& t.word from rfl, UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true]

@[simp, grind =] theorem mem_diff {s t : PackedSet α} {x : α} : x ∈ s \ t ↔ x ∈ s ∧ ¬ x ∈ t := by
  rw [mem_iff, mem_iff, mem_iff, show (s \ t).word = s.word &&& ~~~t.word from rfl, UInt64.toNat_and, Nat.testBit_and,
    testBit_not (toWord_lt_64 x)]
  simp

@[simp, grind =] theorem mem_erase {s : PackedSet α} {x y : α} : y ∈ s.erase x ↔ y ≠ x ∧ y ∈ s := by
  rw [mem_iff, mem_iff, erase, UInt64.toNat_and, Nat.testBit_and, testBit_not (toWord_lt_64 y), testBit_bit]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun e => h2 (by rw [e]), h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, fun e => h1 (toWord_inj e)⟩

@[simp, grind =] theorem mem_singleton {x y : α} : y ∈ ({x} : PackedSet α) ↔ y = x := by
  show y ∈ insert ∅ x ↔ _; simp

instance : LE (PackedSet α) := ⟨fun s t => ∀ x, x ∈ s → x ∈ t⟩
instance : HasSubset (PackedSet α) := ⟨(· ≤ ·)⟩

/-- Whether every element of `s` is in `t`. -/
@[inline] def subset (s t : PackedSet α) : Bool := (s \ t).isEmpty

theorem subset_iff {s t : PackedSet α} : s.subset t = true ↔ s ⊆ t := by
  rw [subset, isEmpty_iff]
  show _ ↔ ∀ x, x ∈ s → x ∈ t
  simp

@[inline] instance (s t : PackedSet α) : Decidable (s ⊆ t) := decidable_of_iff _ subset_iff

/-- The set of all values. -/
@[inline] def univ : PackedSet α := ⟨low (Ranked.card α), by
  rw [toNat_low (Dense.card_le (α := α))]; have := Nat.two_pow_pos (Ranked.card α); omega⟩

@[simp, grind =] theorem mem_univ {x : α} : (x ∈ (univ : PackedSet α)) = True := by
  have := Ranked.toWord_lt_card x
  rw [mem_iff, univ, testBit_low (Dense.card_le (α := α))]; simp [this]

/-! ## Loops -/

/-- The numbers of all values. -/
@[inline] def numbers (α : Type) [Bits α] [Dense α] : UFin.Range 64 := UFin.upTo 64 (Ranked.card α)

@[inline] def has (s : PackedSet α) (i : UFin 64) : Bool := (s.word >>> i.val) &&& 1 == 1

/-- The elements, in the order of their numbers. -/
def toList (s : PackedSet α) : List α := ((numbers α).toList.filter s.has).map fun i => ofWord i.val

theorem has_iff {s : PackedSet α} {i : UFin 64} : s.has i = s.word.toNat.testBit i.toNat := by
  rw [has, Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt i.isLt,
    UInt64.toNat_one, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, Nat.shiftRight_eq_div_pow]; rfl

theorem stop_numbers : (numbers α).stop.toNat = Ranked.card α := UFin.stop_upTo (by decide) (Dense.card_le (α := α))

@[simp, grind =] theorem mem_toList {s : PackedSet α} {x : α} : x ∈ s.toList ↔ x ∈ s := by
  rw [toList, List.mem_map, mem_iff]
  constructor
  · rintro ⟨i, h, rfl⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.mp h
    rw [UFin.Range.mem_toList, stop_numbers] at h1
    rw [Ranked.toWord_ofWord _ h1]
    rwa [has_iff] at h2
  · intro h
    refine ⟨⟨toWord x, toWord_lt_64 x⟩, List.mem_filter.mpr ⟨?_, ?_⟩, ofWord_toWord x⟩
    · rw [UFin.Range.mem_toList, stop_numbers]; exact Ranked.toWord_lt_card x
    · rw [has_iff]; exact h

@[inline] instance {m : Type → Type} [Monad m] : ForIn m (PackedSet α) α :=
  ⟨fun s b f => ForIn.forIn (numbers α) b fun i b => if s.has i then f (ofWord i.val) b else pure (.yield b)⟩

/-- `for x in s` visits the elements in the order of their numbers. -/
theorem forIn_eq_forIn_toList {m : Type → Type} {γ : Type} [Monad m] [LawfulMonad m] {s : PackedSet α} {f : α → γ → m (ForInStep γ)} {b : γ} :
    ForIn.forIn s b f = ForIn.forIn s.toList b f := by
  refine UFin.Range.forIn_eq_forIn_toList.trans ?_
  rw [toList, List.forIn_map]
  generalize (numbers α).toList = l
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    by_cases h : s.has i
    · rw [List.filter_cons_of_pos h, List.forIn_cons, List.forIn_cons, ite_eq_left h]
      congr 1; funext r; cases r <;> simp [ih]
    · rw [List.filter_cons_of_neg h, List.forIn_cons, ite_eq_right h, pure_bind]; exact ih

/-- The number of elements. -/
@[inline] def size (s : PackedSet α) : Nat := (countBits s.word 0).toNat

/-- The set as marks, one slot of one bit for each value. -/
theorem marks (s : PackedSet α) : Marks (Ranked.card α) 1 (fun i => s.word.toNat.testBit i = true) s.word := ⟨fun j => by
  constructor
  · intro h
    refine ⟨j, Decidable.byContradiction fun c => ?_, by omega, h⟩
    rw [testBit_of_lt s.isLt (Nat.le_of_not_lt c)] at h; cases h
  · rintro ⟨i, _, e, h⟩
    obtain rfl : j = i := by omega
    exact h⟩

@[grind =] theorem size_eq {s : PackedSet α} : s.size = s.toList.length := by
  rw [size, s.marks.count (by decide) (by rw [Nat.mul_one]; exact Dense.card_le (α := α)), toList, List.length_map, ← List.countP_eq_length_filter,
    ← stop_numbers (α := α), ← UFin.Range.map_toNat_toList, List.countP_map]
  exact List.countP_congr fun i _ => by simp [has_iff]

@[inline] def any (s : PackedSet α) (p : α → Bool) : Bool := (numbers α).any fun i => s.has i && p (ofWord i.val)
@[inline] def all (s : PackedSet α) (p : α → Bool) : Bool := !s.any fun x => !p x

@[grind =] theorem any_iff {s : PackedSet α} {p : α → Bool} : s.any p = true ↔ ∃ x, x ∈ s ∧ p x = true := by
  have : s.any p = s.toList.any p := by
    rw [any, UFin.Range.any_eq_any_toList, toList, List.any_map, List.any_filter]; rfl
  simp [this]

@[grind =] theorem all_iff {s : PackedSet α} {p : α → Bool} : s.all p = true ↔ ∀ x, x ∈ s → p x = true := by
  rw [all, Bool.not_eq_true', Bool.eq_false_iff, Ne, any_iff]; simp

@[inline] def foldl {γ : Type} (f : γ → α → γ) (b : γ) (s : PackedSet α) : γ := Id.run (ForIn.forIn s b fun x b => pure (.yield (f b x)))

theorem foldl_eq {γ : Type} {f : γ → α → γ} {b : γ} {s : PackedSet α} : s.foldl f b = s.toList.foldl f b := by
  rw [foldl, forIn_eq_forIn_toList]; simp

/-- The elements that satisfy `p`. -/
@[inline] def filter (p : α → Bool) (s : PackedSet α) : PackedSet α := s.foldl (fun t x => if p x then t.insert x else t) ∅

@[simp, grind =] theorem mem_filter {s : PackedSet α} {p : α → Bool} {x : α} : x ∈ s.filter p ↔ x ∈ s ∧ p x = true := by
  have : ∀ (l : List α) (t : PackedSet α), x ∈ l.foldl (fun t x => if p x then t.insert x else t) t ↔ x ∈ t ∨ (x ∈ l ∧ p x = true) := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro t
      rw [List.foldl_cons, ih]
      split <;> grind
  rw [filter, foldl_eq, this]; simp

/-! ## The set as a field -/

@[inline] instance : DecidableEq (PackedSet α) := fun s t => decidable_of_iff (s.word = t.word) ⟨ext_word, congrArg _⟩

@[inline] instance : Hashable (PackedSet α) := ⟨fun s => hash s.word⟩

instance [Repr α] : Repr (PackedSet α) := ⟨fun s p => reprPrec s.toList p⟩
instance [ToString α] : ToString (PackedSet α) := ⟨fun s => toString s.toList⟩

@[inline] def decode (w : UInt64) : PackedSet α := ⟨w &&& low (Ranked.card α), lt_card fun i hi => by
  rw [UInt64.toNat_and, Nat.testBit_and, testBit_low (Dense.card_le (α := α))]; simp; omega⟩

@[inline] instance : Bits (PackedSet α) where
  bits := Ranked.card α
  bits_le := Dense.card_le
  toWord := word
  ofWord := decode
  ofWord_toWord s := by
    refine ext_word (Bits.ext fun i hi => ?_)
    rw [decode, UInt64.toNat_and, Nat.testBit_and, testBit_low (Dense.card_le (α := α))]
    by_cases h : i < Ranked.card α
    · simp [h]
    · simp [h, testBit_of_lt s.isLt (by omega : Ranked.card α ≤ i)]
  toWord_lt s := s.isLt

end PackedSet
