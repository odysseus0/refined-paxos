module

public import Flat.Ops
public import Bits

@[expose] public section

/-! # Next states without a list

`next : σ → List σ` is good to state things and slow to run. A `Yield τ` is a program that puts some values of `τ` at the end of an array. It is put together from the parts
below. The compiler joins them into one program and builds no list, and `simp` and `grind` know which values each part gives. -/

/-- A program that puts some values of `τ` at the end of an array. -/
structure Yield (τ : Type) [Flat τ] where
  run : FlatArray τ → FlatArray τ
  law : ∀ a, (run a).toArray = a.toArray ++ (run ∅).toArray

namespace Yield
variable {τ : Type} [Flat τ]

/-- The values in their order. -/
def toList (g : Yield τ) : List τ := (g.run ∅).toArray.toList

instance : Membership τ (Yield τ) := ⟨fun g t => t ∈ g.toList⟩

theorem mem_def {g : Yield τ} {t : τ} : t ∈ g ↔ t ∈ g.toList := Iff.rfl

@[simp, grind =] theorem toArray_run {g : Yield τ} {a : FlatArray τ} : (g.run a).toArray = a.toArray ++ g.toList.toArray := by rw [g.law, toList]

@[simp, grind =] theorem mem_run {g : Yield τ} {a : FlatArray τ} {t : τ} : t ∈ g.run a ↔ t ∈ a ∨ t ∈ g := by
  rw [FlatArray.mem_def, toArray_run, Array.mem_append]; simp [mem_def, FlatArray.mem_def]

theorem law_of {run : FlatArray τ → FlatArray τ} (l : List τ) (h : ∀ a, (run a).toArray = a.toArray ++ l.toArray) (a : FlatArray τ) :
    (run a).toArray = a.toArray ++ (run ∅).toArray := by simp [h]

/-- The list that a program stands for. -/
theorem toList_of {g : Yield τ} {l : List τ} (h : ∀ a, (g.run a).toArray = a.toArray ++ l.toArray) : g.toList = l := by simp [toList, h]

/-- No value. -/
@[inline] def none : Yield τ := ⟨fun a => a, law_of [] (by simp)⟩
@[simp] theorem toList_none : (none : Yield τ).toList = [] := toList_of (by simp [none])

/-- A call and not the text of `push`. The compiler makes one function of two equal parts, and if that is more than a call, it becomes an object. -/
@[specialize] def put (a : FlatArray τ) (t : Unit → τ) : FlatArray τ := a.push (t ())

/-- `put` for a value of at most four words, which come one by one. A value of several words is an object when it is handed to a function, and its words are not. -/
@[specialize] def putWords (a : FlatArray τ) (x₀ x₁ x₂ x₃ : UInt64) : FlatArray τ :=
  a.push (Flat.ofWords fun i _ => if i = 0 then x₀ else if i = 1 then x₁ else if i = 2 then x₂ else x₃)

/-- A word of `t`, or 0 if it has fewer. -/
@[inline] def word (t : τ) (i : Nat) : UInt64 := if h : i < Flat.words τ then Flat.word t i h else 0

theorem putWords_eq (h : Flat.words τ ≤ 4) {a : FlatArray τ} {t : τ} : putWords a (word t 0) (word t 1) (word t 2) (word t 3) = a.push t := by
  rw [putWords]
  congr 1
  refine .trans (congrArg _ ?_) (Flat.ofWords_word t)
  funext i hi
  unfold word
  iterate 3
    split
    · subst_vars; rw [dite_eq_left hi]
  obtain rfl : i = 3 := by omega
  rw [dite_eq_left hi]

/-- One value. The program makes `t` only where it is needed, also behind a `when`. If a function of your own takes the value and calls `one`, mark it `@[macro_inline]` too. -/
@[macro_inline] def one (t : τ) : Yield τ :=
  ⟨fun a => if Flat.words τ ≤ 4 then let t := t; putWords a (word t 0) (word t 1) (word t 2) (word t 3) else put a fun _ => t,
    law_of [t] fun a => by split <;> simp [put, putWords_eq, *]⟩
@[simp] theorem toList_one {t : τ} : (one t).toList = [t] := toList_of fun a => by simp only [one]; split <;> simp [put, putWords_eq, *]

/-- The values of `g` and then those of `h`. -/
@[inline] def append (g h : Yield τ) : Yield τ := ⟨fun a => h.run (g.run a), law_of (g.toList ++ h.toList) (by simp)⟩

@[inline] instance : Append (Yield τ) := ⟨append⟩
@[simp] theorem toList_append {g h : Yield τ} : (g ++ h).toList = g.toList ++ h.toList := toList_of fun a => by show (h.run (g.run a)).toArray = _; simp

/-- The values of `g`, if `c` holds. -/
@[inline] def when (c : Bool) (g : Yield τ) : Yield τ := ⟨fun a => bif c then g.run a else a, law_of (if c then g.toList else []) (by cases c <;> simp)⟩
@[simp] theorem toList_when {c : Bool} {g : Yield τ} : (when c g).toList = if c then g.toList else [] := toList_of (by cases c <;> simp [when])

/-! ## Loops -/

theorem succ_toNat {i n : UInt64} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_add, UInt64.toNat_one]; exact Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)

theorem lt_succ {i s n : UInt64} (h : s < n) : i < s + 1 ↔ i < s ∨ i = s := by
  simp only [UInt64.lt_iff_toNat_lt, succ_toNat h, ← UInt64.toNat_inj]; omega

@[specialize] def upToU (g : UInt64 → Yield τ) (n i : UInt64) (a : FlatArray τ) : FlatArray τ :=
  if h : i < n then upToU g n (i + 1) ((g i).run a) else a
termination_by n.toNat - i.toNat
decreasing_by
  have := UInt64.lt_iff_toNat_lt.mp h
  have := succ_toNat h
  omega

theorem toArray_upToU {g : UInt64 → Yield τ} {n i : UInt64} {a : FlatArray τ} (h : i ≤ n) :
    (upToU g n i a).toArray = a.toArray ++ ((List.range' i.toNat (n.toNat - i.toNat)).flatMap fun i => (g (.ofNat i)).toList).toArray := by
  fun_induction upToU g n i a with
  | case1 i a hi ih =>
    have e := succ_toNat hi
    have hi := UInt64.lt_iff_toNat_lt.mp hi
    rw [ih (UInt64.le_iff_toNat_le.mpr (by omega)), e, show n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 by omega, List.range'_succ]
    simp
  | case2 i a hi =>
    have := UInt64.le_iff_toNat_le.mp h
    have : ¬ i.toNat < n.toNat := fun h => hi (UInt64.lt_iff_toNat_lt.mpr h)
    simp [show n.toNat - i.toNat = 0 by omega]

theorem upToU_eq {g : UInt64 → Yield τ} {n : UInt64} (a : FlatArray τ) :
    (upToU g n 0 a).toArray = a.toArray ++ ((List.range n.toNat).flatMap fun i => (g (.ofNat i)).toList).toArray := by
  rw [toArray_upToU (UInt64.le_iff_toNat_le.mpr (by simp)), List.range_eq_range']; rfl

/-- The values of `g i` for `i = 0, 1, …, n - 1`. -/
@[inline] def upTo (n : UInt64) (g : UInt64 → Yield τ) : Yield τ := ⟨upToU g n 0, law_of _ upToU_eq⟩
@[simp] theorem toList_upTo {n : UInt64} {g : UInt64 → Yield τ} : (upTo n g).toList = (List.range n.toNat).flatMap fun i => (g (.ofNat i)).toList := toList_of upToU_eq

theorem toNat_pow {c : UInt64} {i : Nat} : (c ^ i).toNat = c.toNat ^ i % 2 ^ 64 := by
  induction i with
  | zero => simp
  | succ i ih => rw [UInt64.pow_succ, UInt64.toNat_mul, ih, Nat.mod_mul_mod]; rfl

/-! ## Which values -/

section mem
variable {t : τ} {g h : Yield τ}

@[simp, grind =] theorem mem_none : t ∈ (none : Yield τ) ↔ False := by simp [mem_def]
@[simp, grind =] theorem mem_one {u : τ} : t ∈ one u ↔ t = u := by simp [mem_def]
@[simp, grind =] theorem mem_append : t ∈ g ++ h ↔ t ∈ g ∨ t ∈ h := by simp [mem_def]
@[simp, grind =] theorem mem_when {c : Bool} : t ∈ when c g ↔ c = true ∧ t ∈ g := by cases c <;> simp [mem_def]
@[simp, grind =] theorem mem_upTo {n : UInt64} {g : UInt64 → Yield τ} : t ∈ upTo n g ↔ ∃ i < n, t ∈ g i := by
  simp only [mem_def, toList_upTo, List.mem_flatMap, List.mem_range]
  exact ⟨fun ⟨k, hk, h⟩ => ⟨.ofNat k, UInt64.lt_iff_toNat_lt.mpr (by rwa [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hk n.toNat_lt)]), h⟩,
    fun ⟨i, hi, h⟩ => ⟨i.toNat, UInt64.lt_iff_toNat_lt.mp hi, by simpa using h⟩⟩

end mem

section over
variable {α : Type}

theorem run_foldl {l : List α} {g : α → Yield τ} (a : FlatArray τ) : (l.foldl (fun a x => (g x).run a) a).toArray = a.toArray ++ (l.flatMap fun x => (g x).toList).toArray := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih]

/-- The values of `g x` for each `x` of a list. -/
@[inline] def over (l : List α) (g : α → Yield τ) : Yield τ := ⟨fun a => l.foldl (fun a x => (g x).run a) a, law_of _ run_foldl⟩
@[simp, grind =] theorem mem_over {l : List α} {g : α → Yield τ} {t : τ} : t ∈ over l g ↔ ∃ x ∈ l, t ∈ g x := by
  have : (over l g).toList = l.flatMap fun x => (g x).toList := toList_of fun a => run_foldl a
  rw [mem_def, this, List.mem_flatMap]; rfl

end over

/-- Whether `p` holds of `i, i + 1, …, n - 1`. -/
@[specialize] def allU (p : UInt64 → Bool) (n i : UInt64) : Bool := if _h : i < n then (if p i then allU p n (i + 1) else false) else true
termination_by n.toNat - i.toNat
decreasing_by
  have := UInt64.lt_iff_toNat_lt.mp ‹_›
  have := Yield.succ_toNat ‹_›
  omega

theorem allU_iff {p : UInt64 → Bool} {n i : UInt64} : allU p n i = true ↔ ∀ c, i ≤ c → c < n → p c = true := by
  fun_induction allU p n i with
  | case1 i h hp ih =>
    rw [ih]
    have e := Yield.succ_toNat h
    refine ⟨fun H c h1 h2 => ?_, fun H c h1 h2 => H c ?_ h2⟩
    · by_cases hc : c = i
      · exact hc ▸ hp
      · refine H c (UInt64.le_iff_toNat_le.mpr ?_) h2
        have := UInt64.le_iff_toNat_le.mp h1; have := mt UInt64.toNat_inj.mp hc; omega
    · have := UInt64.le_iff_toNat_le.mp h1; exact UInt64.le_iff_toNat_le.mpr (by omega)
  | case2 i h hp => exact ⟨nofun, fun H => absurd (H i (UInt64.le_refl _) h) hp⟩
  | case3 i h => exact ⟨fun _ c h1 h2 => absurd (UInt64.lt_of_le_of_lt h1 h2) h, fun _ => rfl⟩
end Yield
