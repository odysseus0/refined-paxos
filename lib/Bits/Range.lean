module

public import Bits.Vec

@[expose] public section

/-! # Loops over machine-word indices

`for i in UFin.upTo N n` gives each `i : UFin N` below `n`. The index is a machine word that is in range by its type, so
`v[i]` needs neither a check nor a proof. -/

namespace UFin

/-- The numbers below `stop`, as `UFin N`. -/
structure Range (N : Nat) where
  stop : UInt64
  le : stop.toNat ≤ N

/-- The numbers below both `n` and `N`. -/
@[inline] def upTo (N n : Nat) : Range N :=
  if h : (UInt64.ofNat n).toNat ≤ N then ⟨UInt64.ofNat n, h⟩
  else ⟨UInt64.ofNat N, by rw [UInt64.toNat_ofNat']; exact Nat.mod_le _ _⟩

namespace Range

variable {N : Nat}

/-- The indices, as a list. -/
def toList (r : Range N) : List (UFin N) :=
  (List.finRange r.stop.toNat).map fun i => ⟨UInt64.ofNat i.1, by
    have h1 := i.2; have h2 := r.stop.toNat_lt; have h3 := r.le
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h1 h2)]; omega⟩

theorem length_toList {r : Range N} : r.toList.length = r.stop.toNat := by simp [toList]

theorem getElem_toList {r : Range N} {i : Nat} (h : i < r.toList.length) : r.toList[i].toNat = i := by
  have h1 := length_toList (r := r) ▸ h
  have h2 := r.stop.toNat_lt
  simp only [toList, List.getElem_map, List.getElem_finRange, UFin.toNat, Fin.cast_mk]
  exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h1 h2)

theorem map_toNat_toList {r : Range N} : r.toList.map UFin.toNat = List.range r.stop.toNat :=
  List.ext_getElem (by simp [length_toList]) fun i h _ => by
    rw [List.getElem_map, getElem_toList (by simpa using h), List.getElem_range]

@[grind =] theorem mem_toList {r : Range N} {i : UFin N} : i ∈ r.toList ↔ i.toNat < r.stop.toNat := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
    rw [getElem_toList]; exact length_toList (r := r) ▸ hk
  · intro h
    have hk : i.toNat < r.toList.length := by rw [length_toList]; exact h
    exact List.mem_iff_getElem.mpr ⟨i.toNat, hk, UFin.ext (UInt64.toNat_inj.mp (getElem_toList hk))⟩

theorem nodup_toList {r : Range N} : r.toList.Nodup :=
  (List.pairwise_map.mp (map_toNat_toList (r := r) ▸ List.nodup_range)).imp fun h e => h (congrArg _ e)

theorem succ_toNat {i n : UInt64} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  have h2 := n.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]

@[inline] def elem (r : Range N) (i : UInt64) (h : i < r.stop) : UFin N :=
  ⟨i, Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) r.le⟩

theorem drop_eq {r : Range N} {i : UInt64} (h : i < r.stop) :
    r.toList.drop i.toNat = r.elem i h :: r.toList.drop (i.toNat + 1) := by
  have hi : i.toNat < r.toList.length := by rw [length_toList]; exact UInt64.lt_iff_toNat_lt.mp h
  rw [List.drop_eq_getElem_cons hi]
  congr 1
  exact UFin.ext (UInt64.toNat_inj.mp (getElem_toList hi))

theorem drop_nil {r : Range N} {i : UInt64} (h : ¬ i < r.stop) : r.toList.drop i.toNat = [] :=
  List.drop_eq_nil_of_le (by rw [length_toList]; exact Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr h))

@[specialize] def forInU {m : Type → Type} {β : Type} [Monad m] (r : Range N) (f : UFin N → β → m (ForInStep β))
    (i : UInt64) (b : β) : m β :=
  if h : i < r.stop then do
    match ← f (r.elem i h) b with
    | .done b => pure b
    | .yield b => forInU r f (i + 1) b
  else pure b
termination_by r.stop.toNat - i.toNat
decreasing_by have := UInt64.lt_iff_toNat_lt.mp h; rw [succ_toNat h]; omega

@[inline] instance {m : Type → Type} [Monad m] : ForIn m (Range N) (UFin N) := ⟨fun r b f => r.forInU f 0 b⟩

theorem forInU_eq {m : Type → Type} {β : Type} [Monad m] {r : Range N} {f : UFin N → β → m (ForInStep β)} (i : UInt64) (b : β) :
    r.forInU f i b = ForIn.forIn (r.toList.drop i.toNat) b f := by
  fun_induction forInU r f i b with
  | case1 i b h ih =>
    rw [drop_eq h, List.forIn_cons]
    congr 1; funext x
    cases x with
    | done b => rfl
    | yield b => simp only [ih, succ_toNat h]
  | case2 i b h => rw [drop_nil h, List.forIn_nil]

/-- `for i in r` visits the indices in order. -/
theorem forIn_eq_forIn_toList {m : Type → Type} {β : Type} [Monad m] {r : Range N} {f : UFin N → β → m (ForInStep β)} {b : β} :
    ForIn.forIn r b f = ForIn.forIn r.toList b f := by
  show r.forInU f 0 b = _
  rw [forInU_eq]; simp

@[specialize] def anyU (r : Range N) (p : UFin N → Bool) (i : UInt64) : Bool :=
  if h : i < r.stop then if p (r.elem i h) then true else anyU r p (i + 1) else false
termination_by r.stop.toNat - i.toNat
decreasing_by have := UInt64.lt_iff_toNat_lt.mp h; rw [succ_toNat h]; omega

@[inline] def any (r : Range N) (p : UFin N → Bool) : Bool := r.anyU p 0
@[inline] def all (r : Range N) (p : UFin N → Bool) : Bool := !r.any fun i => !p i

theorem any_eq_any_toList {r : Range N} {p : UFin N → Bool} : r.any p = r.toList.any p := by
  have : ∀ i, r.anyU p i = (r.toList.drop i.toNat).any p := by
    intro i
    fun_induction anyU r p i with
    | case1 i h hp => rw [drop_eq h, List.any_cons, hp, Bool.true_or]
    | case2 i h hp ih => rw [drop_eq h, List.any_cons, ih, succ_toNat h]; simp [hp]
    | case3 i h => rw [drop_nil h]; rfl
  exact (this 0).trans (by simp)

@[simp] theorem any_eq_true {r : Range N} {p : UFin N → Bool} : r.any p = true ↔ ∃ i : UFin N, i.toNat < r.stop.toNat ∧ p i = true := by
  simp [any_eq_any_toList, mem_toList]

@[specialize] def countU (r : Range N) (p : UFin N → Bool) (i acc : UInt64) : UInt64 :=
  if h : i < r.stop then countU r p (i + 1) (if p (r.elem i h) then acc + 1 else acc) else acc
termination_by r.stop.toNat - i.toNat
decreasing_by have := UInt64.lt_iff_toNat_lt.mp h; rw [succ_toNat h]; omega

/-- How many indices satisfy `p`. -/
@[inline] def countP (r : Range N) (p : UFin N → Bool) : Nat := (r.countU p 0 0).toNat

theorem countP_eq_countP_toList {r : Range N} {p : UFin N → Bool} : r.countP p = r.toList.countP p := by
  have : ∀ i acc, acc.toNat ≤ i.toNat → i.toNat ≤ r.stop.toNat →
      (r.countU p i acc).toNat = acc.toNat + (r.toList.drop i.toNat).countP p := by
    intro i acc
    fun_induction countU r p i acc with
    | case1 i acc h ih =>
      simp only [dite_eq_ite] at ih
      intro h1 h2
      have h3 := UInt64.lt_iff_toNat_lt.mp h
      have h4 := r.stop.toNat_lt
      have e : (acc + 1).toNat = acc.toNat + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      rw [ih (by rw [succ_toNat h]; split <;> omega) (by rw [succ_toNat h]; omega), drop_eq h, List.countP_cons, succ_toNat h]
      split <;> omega
    | case2 i acc h => intro _ _; rw [drop_nil h]; rfl
  exact (this 0 0 (Nat.le_refl _) (Nat.zero_le _)).trans (by simp)

end Range

theorem stop_upTo {N n : Nat} (hN : N < 2 ^ 64) (h : n ≤ N) : (upTo N n).stop.toNat = n := by
  have : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  unfold upTo
  rw [dite_eq_left (by omega)]; exact this

end UFin
