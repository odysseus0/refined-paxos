module

public import Flat.SetOps

@[expose] public section

/-! # Hash maps that store keys and values directly

`FlatMap κ ν` has the interface of `Std.HashMap κ ν`. It is one block of memory, laid out as a `FlatSet` of the keys with each value in front of
its key. So a search that finds a key has its value at hand, and the map itself is no object besides the block. -/

open Flat Flat.Probe

namespace Flat.Table

variable {κ ν : Type} [Flat κ] [Flat ν]

/-- The value in front of slot `i`. -/
def value (κ ν : Type) [Flat κ] [Flat ν] (b : ByteArray) (i : Nat) : ν := readAt ν b (loadOff κ ν i)

theorem value_congr {b c : ByteArray} {i j : Nat} (h : loadAt κ ν c j = loadAt κ ν b i) : value κ ν c j = value κ ν b i :=
  readAt_congr fun _ hn => loadAt_eq h hn

/-- `value`, as compiled. -/
@[inline] def valueU (b : @& ByteArray) (h : WF κ ν b) (hf : b.size < USize.size) (i : USize) (hi : i.toNat ≤ cap κ ν b) : ν :=
  readU ν b (loadOffU κ ν i) hf (by rw [loadOffU_toNat h.toBody.toShape hf hi]; exact h.toBody.toShape.load_le hi)

theorem valueU_eq {b : ByteArray} {h : WF κ ν b} {hf : b.size < USize.size} {i : USize} {hi : i.toNat ≤ cap κ ν b} : valueU b h hf i hi = value κ ν b i.toNat := by
  rw [valueU, readU_eq, loadOffU_toNat h.toBody.toShape hf hi, value]

@[noinline, specialize] def valueSlow (b : @& ByteArray) (x : κ) : ν := value κ ν b (idx ν b x)
@[noinline, specialize] def setValueSlow (b : ByteArray) (x : κ) (v : ν) : ByteArray := let i := idx ν b x; putLoad κ ν (wordOf v) b i

/-- The value of `x`, which is in slot `i`. -/
@[inline] def valueOf (b : @& ByteArray) (h : WF κ ν b) (i : USize) (x : κ) (hi : At? ν (b, i) x) : ν :=
  if hf : Fits b then valueU b h hf.lt i (by rw [hi hf.lt]; exact idx_le h.toBody) else valueSlow b (cold x)

theorem valueOf_eq {b : ByteArray} {h : WF κ ν b} {i : USize} {x : κ} {hi : At? ν (b, i) x} : valueOf b h i x hi = value κ ν b (idx ν b x) := by
  unfold valueOf; split
  · rename_i hf; rw [valueU_eq, hi hf.lt]
  · rw [valueSlow, cold_eq]

/-- Make `v` the value of `x`, which is in slot `i`. -/
@[inline] def setValue (b : ByteArray) (h : WF κ ν b) (i : USize) (x : κ) (hi : At? ν (b, i) x) (v : ν) : ByteArray :=
  if hf : Fits b then
    have hi : i.toNat ≤ cap κ ν b := by rw [hi hf.lt]; exact idx_le h.toBody
    writeU v b (loadOffU κ ν i) hf.lt (by rw [loadOffU_toNat h.toBody.toShape hf.lt hi]; exact h.toBody.toShape.load_le hi)
  else setValueSlow b (cold x) (cold v)

theorem setValue_eq {b : ByteArray} {h : WF κ ν b} {i : USize} {x : κ} {hi : At? ν (b, i) x} {v : ν} :
    setValue b h i x hi v = putLoad κ ν (wordOf v) b (idx ν b x) := by
  unfold setValue; split
  · rename_i hf
    rw [writeU_eq, loadOffU_toNat h.toBody.toShape hf.lt (by rw [hi hf.lt]; exact idx_le h.toBody), hi hf.lt]; rfl
  · rw [setValueSlow, cold_eq, cold_eq]

/-- What giving `x` the value `v` does. -/
theorem putLoad_wf {b : ByteArray} (h : WF κ ν b) {v : ν} {i : Nat} (hi : i ≤ cap κ ν b) :
    WF κ ν (putLoad κ ν (wordOf v) b i) ∧ (∀ y : κ, Mem ν (putLoad κ ν (wordOf v) b i) y ↔ Mem ν b y) ∧ num κ ν (putLoad κ ν (wordOf v) b i) = num κ ν b ∧
      ∀ y : κ, value κ ν (putLoad κ ν (wordOf v) b i) (idx ν (putLoad κ ν (wordOf v) b i) y) = if idx ν b y = i then v else value κ ν b (idx ν b y) := by
  obtain ⟨h1, h2, h3⟩ := putLoad_spec h.toBody.toShape (g := wordOf v) hi
  have hb := h.toBody.putLoad (g := wordOf v) hi
  have hz : (putLoad κ ν (wordOf v) b i).size = b.size := size_putLoad
  have hr : readAt ν (putLoad κ ν (wordOf v) b i) (loadOff κ ν i) = v := readAt_writeAt (h.toBody.toShape.load_le hi)
  generalize putLoad κ ν (wordOf v) b i = c at *
  have hc : cap κ ν c = cap κ ν b := cap_congr hz
  have hs : slot κ ν c = slot κ ν b := funext h2
  refine ⟨⟨hb, by rw [h1 0 (by decide), hc, hs]; exact h.count, by rw [h1 1 (by decide)]; exact h.flag⟩,
    fun y => by unfold Mem; rw [h1 1 (by decide), hc, hs], by unfold num; rw [h1 1 (by decide), hc, hs], fun y => ?_⟩
  rw [idx_congr hz h2]
  split
  · rename_i e; rw [e]; exact hr
  · rename_i e; exact value_congr (by rw [h3, ite_eq_right e])

/-- Two keys of the table have two places. -/
theorem idx_inj {b : ByteArray} (hb : Body κ ν b) {x y : κ} (hx : Mem ν b x) (hy : Mem ν b y) (e : idx ν b x = idx ν b y) : x = y := by
  by_cases h1 : enc x = zero κ <;> by_cases h2 : enc y = zero κ
  · exact enc_inj (h1.trans h2.symm)
  · have := idx_lt hb h2; rw [← e, idx, ite_eq_left h1] at this; omega
  · have := idx_lt hb h1; rw [e, idx, ite_eq_left h2] at this; omega
  · have h3 := (slot_idx hb h1).mp hx
    rw [e, (slot_idx hb h2).mp hy] at h3
    exact enc_inj (Option.some.inj h3).symm

theorem idx_of_mem_all {b : ByteArray} (h : WF κ ν b) {p : κ × Nat} (hp : p ∈ all κ ν b) : idx ν b p.1 = p.2 := by
  have hb := h.toBody
  rcases List.mem_append.mp hp with hp | hp
  · split at hp
    · rename_i hf
      rw [List.mem_singleton.mp hp]
      obtain ⟨x, hx⟩ := h.flag hf
      have e : null κ = x :=
        (congrArg ofWords (by funext i hi; simpa [zero, enc] using (congrArg (fun v => v[i]) hx).symm)).trans (ofWords_word x)
      exact idx_zero (e ▸ hx)
    · simp at hp
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hj, hs⟩ := List.mem_filter.mp hj
    have hj : j < cap κ ν b := by have := List.mem_range'_1.mp hj; omega
    exact idx_eq hb hj (hb.enc_readAt hj (Option.isSome_iff_ne_none.mp hs))

end Flat.Table

/-- A hash map whose keys and values are stored directly. The interface follows `Std.HashMap`. -/
structure FlatMap (κ ν : Type) [Flat κ] [Flat ν] where
  /-- the table of a `FlatSet`, with a value in front of each key -/
  bytes : ByteArray
  wf : Table.WF κ ν bytes

namespace FlatMap

open Table

variable {κ ν : Type} [Flat κ] [Flat ν]

/-- No keys, and room for `n` of them before the map first grows. -/
def emptyWithCapacity (n : Nat := 8) : FlatMap κ ν := ⟨fresh κ ν (FlatSet.slotsFor n), fresh_wf FlatSet.slotsFor_pow⟩

/-- The same map, for the check that `FlatSet.markLinear` explains. -/
@[never_extract, inline] def markLinear (m : FlatMap κ ν) : FlatMap κ ν := ⟨m.bytes.markLinear, m.wf⟩

@[simp, grind =] theorem markLinear_eq {m : FlatMap κ ν} : m.markLinear = m := rfl

instance : EmptyCollection (FlatMap κ ν) := ⟨emptyWithCapacity⟩
instance : Inhabited (FlatMap κ ν) := ⟨∅⟩
instance : Membership κ (FlatMap κ ν) := ⟨fun m x => Mem ν m.bytes x⟩

@[inline] def contains (m : @& FlatMap κ ν) (x : κ) : Bool := Table.contains m.bytes m.wf x

theorem contains_iff_mem {m : FlatMap κ ν} {x : κ} : m.contains x = true ↔ x ∈ m := Table.contains_iff

/-- `contains` for `x ∈ m`. It is not `@[inline]`: Lean copies the code of an instance into a program before it specializes only if that code has no
branch, and else the search runs with one closure call for each word. -/
def containsFn (m : @& FlatMap κ ν) (x : κ) : Bool := m.contains x

@[inline] instance {m : FlatMap κ ν} {x : κ} : Decidable (x ∈ m) := decidable_of_iff (m.containsFn x = true) contains_iff_mem

/-- `get?` without machine words. It is what the theorems are about, and what runs on a table larger than memory. -/
def look (m : FlatMap κ ν) (x : κ) : Option ν := if x ∈ m then some (value κ ν m.bytes (idx ν m.bytes x)) else none

@[noinline, specialize] def lookCold (m : @& FlatMap κ ν) (x : κ) : Option ν := m.look x

@[inline] def get? (m : @& FlatMap κ ν) (x : κ) : Option ν :=
  if hf : Fits m.bytes then
    let ⟨(i, full), h⟩ := locate m.bytes m.wf hf.lt x
    if full then some (valueU m.bytes m.wf hf.lt i (by rw [h.1]; exact idx_le m.wf.toBody)) else none
  else m.lookCold (cold x)

theorem get?_eq_look {m : FlatMap κ ν} {x : κ} : m.get? x = m.look x := by
  unfold get?
  split
  · dsimp only
    generalize locate m.bytes m.wf _ x = r
    obtain ⟨⟨i, full⟩, h1, h2⟩ := r
    dsimp only at h1 h2 ⊢
    unfold look
    by_cases h : x ∈ m
    · rw [ite_eq_left (h2.mpr h), ite_eq_left h, valueU_eq, h1]
    · rw [ite_eq_right (mt h2.mp h), ite_eq_right h]
  · rw [lookCold, cold_eq]

/-! ## Changing one value -/

/-- What putting `f` of the old value at `x` does. -/
structure Stored (m : FlatMap κ ν) (x : κ) (f : Option ν → ν) (m' : FlatMap κ ν) : Prop where
  mem : ∀ y : κ, y ∈ m' ↔ y = x ∨ y ∈ m
  num_new : ¬ x ∈ m → num κ ν m'.bytes = num κ ν m.bytes + 1
  num_old : x ∈ m → num κ ν m'.bytes = num κ ν m.bytes
  self : m'.look x = some (f (m.look x))
  other : ∀ y, y ≠ x → m'.look y = m.look y

theorem put_of_inserted {m : FlatMap κ ν} {x : κ} {f : Option ν → ν} {b c : ByteArray} (h : Inserted ν m.bytes x b)
    (hc : c = putLoad κ ν (wordOf (f (m.look x))) b (idx ν b x)) : ∃ hw, Stored m x f ⟨c, hw⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := putLoad_wf h.wf (v := f (m.look x)) (idx_le h.wf.toBody (x := x))
  rw [← hc] at h1 h2 h3 h4
  have hm : ∀ y, y ∈ (⟨c, h1⟩ : FlatMap κ ν) ↔ y = x ∨ y ∈ m := fun y => (h2 y).trans (h.mem y)
  refine ⟨h1, hm, fun h' => by rw [h3]; exact h.num_new h', fun h' => by rw [h3]; exact h.num_old h', ?_, fun y hy => ?_⟩
  · rw [look, ite_eq_left ((hm x).mpr (.inl rfl)), h4, ite_eq_left rfl]
  · unfold look
    by_cases hy' : y ∈ m
    · rw [ite_eq_left ((hm y).mpr (.inr hy')), ite_eq_left hy', h4, ite_eq_right, value_congr (h.load y hy')]
      exact fun e => hy (idx_inj h.wf.toBody ((h.mem y).mpr (.inr hy')) ((h.mem x).mpr (.inl rfl)) e)
    · rw [ite_eq_right (mt (hm y).mp (by simp [hy, hy'])), ite_eq_right hy']

@[inline] def upsert' (m : FlatMap κ ν) (x : κ) (f : Option ν → ν) : {m' : FlatMap κ ν // Stored m x f m'} :=
  let ⟨b, h⟩ := m
  let ⟨(old, c, i), hc⟩ := insertWords ν b h (wordOf x) (fun _ => x) rfl
  -- `f` occurs once, so Lean puts it here and does not have to make an object of the old value
  let v := f (if old then some (valueOf c hc.wf i x hc.place) else none)
  have hv : v = f (look ⟨b, h⟩ x) := by
    refine congrArg f ?_
    rw [look, valueOf_eq]
    by_cases hx : Mem ν b x
    · rw [ite_eq_left (show old = true from hc.old.mpr hx), ite_eq_left (show x ∈ (⟨b, h⟩ : FlatMap κ ν) from hx), value_congr (hc.load x hx)]
    · rw [ite_eq_right (show ¬ old = true from mt hc.old.mp hx), ite_eq_right (show ¬ x ∈ (⟨b, h⟩ : FlatMap κ ν) from hx)]
  have hp := put_of_inserted (m := ⟨b, h⟩) (f := f) hc.toInserted (c := setValue c hc.wf i x hc.place v) (by rw [setValue_eq, hv])
  ⟨⟨setValue c hc.wf i x hc.place v, hp.choose⟩, hp.choose_spec⟩

/-- Put `f` of the old value at `x`, or `f none` if there is none. It searches once. -/
@[inline] def upsert (m : FlatMap κ ν) (x : κ) (f : Option ν → ν) : FlatMap κ ν := (m.upsert' x f).1

theorem stored_upsert {m : FlatMap κ ν} {x : κ} {f : Option ν → ν} : Stored m x f (m.upsert x f) := (m.upsert' x f).2

/-- The old value of `x`, and the map with `v` at `x` if there was none. It searches once. -/
@[inline] def getThenInsertIfNew?' (m : FlatMap κ ν) (x : κ) (v : ν) : {r : Option ν × FlatMap κ ν // r.1 = m.look x ∧ Stored m x (·.getD v) r.2} :=
  let ⟨b, h⟩ := m
  let ⟨(old, c, i), hc⟩ := insertWords ν b h (wordOf x) (fun _ => x) rfl
  if hx : old then
    have hx : Mem ν b x := hc.old.mp hx
    have hl : ∀ y, look ⟨c, hc.wf⟩ y = look ⟨b, h⟩ y := fun y => by
      have hm : y ∈ (⟨c, hc.wf⟩ : FlatMap κ ν) ↔ y ∈ (⟨b, h⟩ : FlatMap κ ν) := (hc.mem y).trans ⟨fun | .inl e => e ▸ hx | .inr h => h, .inr⟩
      unfold look
      by_cases hy : y ∈ (⟨b, h⟩ : FlatMap κ ν)
      · rw [ite_eq_left (hm.mpr hy), ite_eq_left hy, value_congr (hc.load y hy)]
      · rw [ite_eq_right (mt hm.mp hy), ite_eq_right hy]
    ⟨(some (valueOf c hc.wf i x hc.place), ⟨c, hc.wf⟩), by
      rw [← hl, look, ite_eq_left (show x ∈ (⟨c, hc.wf⟩ : FlatMap κ ν) from (hc.mem x).mpr (.inl rfl)), valueOf_eq],
      hc.mem, fun hn => absurd hx hn, hc.num_old, by
        rw [hl, look, ite_eq_left (show x ∈ (⟨b, h⟩ : FlatMap κ ν) from hx)]; rfl, fun y _ => hl y⟩
  else
    have hx : ¬ Mem ν b x := mt hc.old.mpr hx
    have hl : look ⟨b, h⟩ x = none := by rw [look, ite_eq_right (show ¬ x ∈ (⟨b, h⟩ : FlatMap κ ν) from hx)]
    have hp := put_of_inserted (m := ⟨b, h⟩) (f := (·.getD v)) hc.toInserted (c := setValue c hc.wf i x hc.place v) (by rw [setValue_eq, hl]; rfl)
    ⟨(none, ⟨setValue c hc.wf i x hc.place v, hp.choose⟩), hl.symm, hp.choose_spec⟩

/-- `f` of the value of `x`, if there is one. It searches once. -/
@[inline] def modify' (m : FlatMap κ ν) (x : κ) (f : ν → ν) : {m' : FlatMap κ ν // (∀ v, m.look x = some v → Stored m x (fun _ => f v) m') ∧ (¬ x ∈ m → m' = m)} :=
  let ⟨b, h⟩ := m
  let ⟨(i, full), hi⟩ := locateAny b h x
  if hx : full then
    have hx : Mem ν b x := hi.2.mp hx
    let v := f (valueOf b h i x hi.1)
    have hv : ∀ w, look ⟨b, h⟩ x = some w → v = f w := fun w hw => by
      rw [look, ite_eq_left (show x ∈ (⟨b, h⟩ : FlatMap κ ν) from hx)] at hw
      exact congrArg f (valueOf_eq.trans (Option.some.inj hw))
    have hp := put_of_inserted (m := ⟨b, h⟩) (x := x) (f := fun _ => v) (.same h hx) (c := setValue b h i x hi.1 v) setValue_eq
    ⟨⟨setValue b h i x hi.1 v, hp.choose⟩, fun w hw => by rw [← hv w hw]; exact hp.choose_spec, fun hn => absurd hx hn⟩
  else ⟨⟨b, h⟩, fun w hw => by rw [look, ite_eq_right (show ¬ x ∈ (⟨b, h⟩ : FlatMap κ ν) from mt hi.2.mpr hx)] at hw; simp at hw, fun _ => rfl⟩

/-! ## The interface of `Std.HashMap` -/

@[inline] def size (m : @& FlatMap κ ν) : Nat := Table.size m.bytes m.wf
@[inline] def isEmpty (m : @& FlatMap κ ν) : Bool := m.size == 0

@[inline] instance : GetElem? (FlatMap κ ν) κ ν fun m x => x ∈ m where
  getElem m x h := (m.get? x).get (by rw [get?_eq_look, look, ite_eq_left h]; rfl)
  getElem? m x := m.get? x
  getElem! m x := match m.get? x with | some v => v | none => default

@[inline] def getD (m : @& FlatMap κ ν) (x : κ) (v : ν) : ν := match m.get? x with | some v => v | none => v

@[inline] def insert (m : FlatMap κ ν) (x : κ) (v : ν) : FlatMap κ ν := m.upsert x fun _ => v
/-- `insert`, unless there is a value already. -/
@[inline] def insertIfNew (m : FlatMap κ ν) (x : κ) (v : ν) : FlatMap κ ν := m.upsert x (·.getD v)
@[inline] def getThenInsertIfNew? (m : FlatMap κ ν) (x : κ) (v : ν) : Option ν × FlatMap κ ν := (m.getThenInsertIfNew?' x v).1
@[inline] def modify (m : FlatMap κ ν) (x : κ) (f : ν → ν) : FlatMap κ ν := (m.modify' x f).1

theorem getElem?_eq_look {m : FlatMap κ ν} {x : κ} : m[x]? = m.look x := get?_eq_look

instance : LawfulGetElem (FlatMap κ ν) κ ν fun m x => x ∈ m where
  getElem?_def m x inst := by
    have : m[x]? = m.look x := get?_eq_look
    cases inst <;> rename_i h
    · rw [this, look, ite_eq_right h, dite_eq_right h]
    · rw [dite_eq_left h]; exact (Option.some_get _).symm
  getElem!_def m x := rfl

theorem contains_iff {m : FlatMap κ ν} {x : κ} : m.contains x = true ↔ x ∈ m := contains_iff_mem

@[grind =] theorem isSome_getElem? {m : FlatMap κ ν} {x : κ} : m[x]?.isSome = true ↔ x ∈ m := by
  rw [getElem?_eq_look, look]; split <;> simp_all

theorem getD_eq {m : FlatMap κ ν} {x : κ} {v : ν} : m.getD x v = m[x]?.getD v := by
  show (match m[x]? with | some v => v | none => v) = _
  cases m[x]? <;> rfl

theorem size_emptyWithCapacity {n : Nat} : (emptyWithCapacity n : FlatMap κ ν).size = 0 := size_eq.trans num_fresh
theorem look_emptyWithCapacity {n : Nat} {x : κ} : (emptyWithCapacity n : FlatMap κ ν).look x = none := ite_eq_right not_mem_fresh

theorem stored_getThenInsertIfNew? {m : FlatMap κ ν} {x : κ} {v : ν} : Stored m x (·.getD v) (m.getThenInsertIfNew? x v).2 := (m.getThenInsertIfNew?' x v).2.2
theorem getThenInsertIfNew?_fst {m : FlatMap κ ν} {x : κ} {v : ν} : (m.getThenInsertIfNew? x v).1 = m[x]? := by
  rw [getElem?_eq_look]; exact (m.getThenInsertIfNew?' x v).2.1

theorem modify_eq {m : FlatMap κ ν} {x : κ} {f : ν → ν} : (∀ v, m[x]? = some v → Stored m x (fun _ => f v) (m.modify x f)) ∧ (¬ x ∈ m → m.modify x f = m) := by
  rw [getElem?_eq_look]; exact (m.modify' x f).2

/-! ## All the pairs -/

/-- The pairs, in the order of their slots. -/
def toArray' (m : FlatMap κ ν) : Array (κ × ν) := (Table.toArray κ ν m.bytes).map fun x => (x, value κ ν m.bytes (idx ν m.bytes x))

@[inline] protected def forIn {m : Type → Type} {β : Type} [Monad m] (t : @& FlatMap κ ν) (b : β) (f : κ × ν → β → m (ForInStep β)) : m β :=
  if hf : Fits t.bytes then Table.forAll t.bytes t.wf hf.lt (fun x i h => f (x, valueU t.bytes t.wf hf.lt i h)) b else ForIn.forIn t.toArray' b f

@[inline] instance {m : Type → Type} [Monad m] : ForIn m (FlatMap κ ν) (κ × ν) := ⟨fun t b f => t.forIn b f⟩

theorem toList_toArray' {m : FlatMap κ ν} : m.toArray'.toList = (all κ ν m.bytes).map fun p => (p.1, value κ ν m.bytes p.2) := by
  rw [toArray', Array.toList_map, Table.toList_toArray m.wf, List.map_map]
  exact List.map_congr_left fun p hp => by simp only [Function.comp, idx_of_mem_all m.wf hp]

/-- `for (x, v) in m` visits each pair once. -/
theorem forIn_eq_forIn_toArray' {m : Type → Type} {β : Type} [Monad m] {t : FlatMap κ ν} {f : κ × ν → β → m (ForInStep β)} {b : β} :
    ForIn.forIn t b f = ForIn.forIn t.toArray' b f := by
  show t.forIn b f = _
  unfold FlatMap.forIn
  split
  · rw [Table.forAll_eq (k := fun p => f (p.1, value κ ν t.bytes p.2)) fun x i h => by rw [valueU_eq]]
    rw [← Array.forIn_toList, toList_toArray', FlatSet.forIn_map]
  · rfl

@[inline] def fold {β : Type} (f : β → κ → ν → β) (b : β) (m : @& FlatMap κ ν) : β := Id.run (forIn m b fun p b => pure (.yield (f b p.1 p.2)))

theorem mem_toArray' {m : FlatMap κ ν} {x : κ} {v : ν} : (x, v) ∈ m.toArray' ↔ m[x]? = some v := by
  rw [getElem?_eq_look, look, toArray', Array.mem_map]
  constructor
  · rintro ⟨y, h, e⟩
    rw [Prod.mk.injEq] at e
    obtain ⟨h1, h2⟩ := e
    subst h1
    rw [ite_eq_left (show y ∈ m from (Table.mem_toArray m.wf).mp h), h2]
  · intro h
    split at h
    · rename_i hm; exact ⟨x, (Table.mem_toArray m.wf).mpr hm, by rw [Option.some.inj h]⟩
    · simp at h

/-- `toArray` lists each key once. -/
theorem nodup_toArray_keys {m : FlatMap κ ν} : (m.toArray'.map (·.1)).toList.Nodup := by
  rw [toArray', Array.map_map]
  show (Array.map (fun x => x) _).toList.Nodup
  rw [Array.map_id'' fun _ => rfl]; exact (Table.toArray_spec m.wf).1

theorem size_toArray' {m : FlatMap κ ν} : m.toArray'.size = m.size := by rw [toArray', Array.size_map, (Table.toArray_spec m.wf).2]; exact size_eq.symm

theorem fold_eq' {β : Type} {f : β → κ → ν → β} {b : β} {m : FlatMap κ ν} : m.fold f b = m.toArray'.foldl (fun b p => f b p.1 p.2) b := by
  simp [fold, forIn_eq_forIn_toArray']

@[inline] def toArrayFast (m : FlatMap κ ν) : Array (κ × ν) := m.fold (fun a x v => a.push (x, v)) (.emptyWithCapacity m.size)

@[csimp] theorem toArray'_eq_toArrayFast : @toArray' = @toArrayFast := by
  funext κ ν _ _ m
  rw [toArrayFast, fold_eq']; simp

end FlatMap
