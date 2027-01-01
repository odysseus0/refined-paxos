module

public import Flat.Map
public import Flat.Mirror
public import Std.Data.HashMap
public meta import Lean

@[expose] public section

/-! # The rest of the interface of `Std.HashMap`

One text for all maps of the library. A map brings `insert`, `erase`, `alter`, `m[k]?`, `fold`, `for` and `toList` with their laws. `map_operations` gives it the
other functions, and `map_theorems` the theorems of `Std.HashMap`, in the same words. -/

namespace Flat

/-- What a change of one entry does: the entry of `k` becomes `x`, and the others stay. A map says this with what it finds for each key, and its size. -/
structure Changed {κ ν : Type} (look : κ → Option ν) (size : Nat) (k : κ) (x : Option ν) (look' : κ → Option ν) (size' : Nat) : Prop where
  self : look' k = x
  other : ∀ j, j ≠ k → look' j = look j
  size : size' + (look k).isSome.toNat = size + x.isSome.toNat

set_option hygiene false in
/-- For a map whose changes all say `Put m k x m'`: the entry of `k` becomes `x`, and the others stay. `add` is a change without growing. -/
macro "map_rebuild " M:term : command => `(
  /-- The same map with room for `n` entries. -/
  @[noinline, specialize] def rebuild (m : $M) (n : Nat) : $M := m.fold add (emptyWithCapacity n)

  theorem foldl_add : ∀ (l : List (κ × ν)) (m : $M), (l.map (·.1)).Nodup → (∀ p ∈ l, m.look p.1 = none) →
      (∀ k v, (l.foldl (fun m p => m.add p.1 p.2) m).look k = some v ↔ (k, v) ∈ l ∨ m.look k = some v) ∧
        (l.foldl (fun m p => m.add p.1 p.2) m).size = m.size + l.length
    | [], m, _, _ => by simp
    | (k, v) :: l, m, hd, hm => by
      have hp := put_add (m := m) (k := k) (v := v)
      rw [List.map_cons, List.nodup_cons] at hd
      have hk := hm _ (List.mem_cons_self ..)
      have ⟨h1, h2⟩ := foldl_add l (m.add k v) hd.2 fun p hp' => by
        rw [hp.other _ fun e => hd.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hp')]; exact hm p (List.mem_cons_of_mem _ hp')
      rw [List.foldl_cons]
      refine ⟨fun j u => (h1 j u).trans ?_, by have := hp.size; rw [hk] at this; rw [h2, List.length_cons]; simp at this; omega⟩
      rw [List.mem_cons, Prod.mk.injEq]
      by_cases e : j = k
      · subst e
        rw [hp.self, hk]
        constructor
        · rintro (h | h)
          · exact .inl (.inr h)
          · exact .inl (.inl ⟨rfl, (Option.some.inj h).symm⟩)
        · rintro ((h | h) | h)
          · exact .inr (by rw [h.2])
          · exact .inl h
          · cases h
      · rw [hp.other j e]; simp [e]

  theorem rebuild_spec {m : $M} {n : Nat} : (∀ k, (m.rebuild n).look k = m.look k) ∧ (m.rebuild n).size = m.size := by
    have h := foldl_add m.toList (emptyWithCapacity n : $M) nodup_toList_keys fun _ _ => look_emptyWithCapacity
    unfold rebuild
    rw [fold_eq]
    refine ⟨fun k => Option.ext fun v => ?_, by rw [h.2, length_toList, size_emptyWithCapacity, Nat.zero_add]⟩
    rw [h.1, mem_toList_iff_look, look_emptyWithCapacity]; simp)

set_option hygiene false in
/-- The functions of a map that come from its others. `M` is the map from `κ` to `ν`. -/
macro "map_operations " M:term : command => `(
  @[inline] def get! [Inhabited ν] (m : @& $M) (k : κ) : ν := m[k]!
  @[inline] def getKey? (m : @& $M) (k : κ) : Option κ := if k ∈ m then some k else none
  /-- The key of the map that equals `k`. Here that is `k` itself. -/
  @[inline] def getKey (m : @& $M) (k : κ) (_ : k ∈ m) : κ := k
  @[inline] def getKeyD (m : @& $M) (k fallback : κ) : κ := if k ∈ m then k else fallback
  @[inline] def getKey! [Inhabited κ] (m : @& $M) (k : κ) : κ := m.getKeyD k default

  /-- Is `k` in the map? It is in the new one. -/
  @[inline] def containsThenInsert (m : $M) (k : κ) (v : ν) : Bool × $M := let b := m.contains k; (b, m.insert k v)
  @[inline] def containsThenInsertIfNew (m : $M) (k : κ) (v : ν) : Bool × $M := let b := m.contains k; (b, m.insertIfNew k v)

  theorem fold_eq_foldl_toList {β : Type} {f : β → κ → ν → β} {b : β} {m : $M} : m.fold f b = m.toList.foldl (fun b p => f b p.1 p.2) b := fold_eq

  @[inline] def toArray (m : $M) : Array (κ × ν) := m.fold (fun a k v => a.push (k, v)) (.emptyWithCapacity m.size)

  @[simp, grind =] theorem toList_toArray {m : $M} : m.toArray.toList = m.toList := by
    rw [toArray, fold_eq, List.foldl_push_eq_append']; simp

  /-- The keys, each once. -/
  @[inline] def keys (m : $M) : List κ := m.toList.map (·.1)
  @[inline] def values (m : $M) : List ν := m.toList.map (·.2)
  @[inline] def keysArray (m : $M) : Array κ := m.fold (fun a x _ => a.push x) (.emptyWithCapacity m.size)
  @[inline] def valuesArray (m : $M) : Array ν := m.fold (fun a _ v => a.push v) (.emptyWithCapacity m.size)

  /-- If a key comes twice, the later value stays. -/
  @[inline] def insertMany {ρ : Type} [ForIn Id ρ (κ × ν)] (m : $M) (xs : ρ) : $M :=
    Id.run (forIn xs m fun p m => pure (.yield (m.insert p.1 p.2)))
  @[inline] def ofList (xs : List (κ × ν)) : $M := insertMany ∅ xs
  @[inline] def ofArray (xs : @& Array (κ × ν)) : $M := insertMany ∅ xs
  @[inline] def filter (p : κ → ν → Bool) (m : @& $M) : $M := m.fold (fun t x v => if p x v then t.insert x v else t) ∅

  @[inline] def partition (p : κ → ν → Bool) (m : @& $M) : $M × $M := (m.filter p, m.filter fun x v => !p x v)
  instance [Repr κ] [Repr ν] : Repr $M := ⟨fun m n => reprPrec m.toList n⟩

  @[inline] def union (m t : $M) : $M := m.insertMany t
  @[inline] def inter (m t : @& $M) : $M := m.filter fun k _ => k ∈ t
  @[inline] def diff (m t : @& $M) : $M := m.filter fun k _ => !t.contains k
  /-- A key of both maps has its value from the second one. -/
  @[inline] instance : Union ($M) := ⟨union⟩
  /-- The entries of the first map whose key is in the second. -/
  @[inline] instance : Inter ($M) := ⟨inter⟩
  @[inline] instance : SDiff ($M) := ⟨diff⟩
  @[inline] instance : Insert (κ × ν) ($M) := ⟨fun p m => m.insert p.1 p.2⟩
  @[inline] instance : Singleton (κ × ν) ($M) := ⟨fun p => (∅ : $M).insert p.1 p.2⟩

  @[inline] def foldM {m' : Type → Type} [Monad m'] {β : Type} (f : β → κ → ν → m' β) (b : β) (m : @& $M) : m' β := forIn m b fun p b => .yield <$> f b p.1 p.2
  @[inline] def forM {m' : Type → Type} [Monad m'] (f : κ → ν → m' PUnit) (m : @& $M) : m' PUnit := forIn m ⟨⟩ fun p b => (fun _ => .yield b) <$> f p.1 p.2
  @[inline] def any (m : @& $M) (p : κ → ν → Bool) : Bool := Id.run (forIn m false fun q _ => pure (if p q.1 q.2 then .done true else .yield false))
  @[inline] def all (m : @& $M) (p : κ → ν → Bool) : Bool := !m.any fun x v => !p x v)

/-- What `Std.ExtHashMap.ofList` says for a list with each key once. -/
theorem getElem?_ofList {κ ν : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] {l : List (κ × ν)} (h : (l.map (·.1)).Nodup) {k : κ} {v : ν} :
    (Std.ExtHashMap.ofList l)[k]? = some v ↔ (k, v) ∈ l := by
  have hd := h
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hd
  constructor
  · intro e
    by_cases hk : k ∈ l.map Prod.fst
    · obtain ⟨⟨k', u⟩, hu, rfl⟩ := List.mem_map.mp hk
      rw [Std.ExtHashMap.getElem?_ofList_of_mem BEq.rfl (hd.imp (by simp)) hu] at e
      rw [← Option.some.inj e]; exact hu
    · rw [Std.ExtHashMap.getElem?_ofList_of_contains_eq_false (by simpa using hk)] at e; cases e
  · exact Std.ExtHashMap.getElem?_ofList_of_mem BEq.rfl (hd.imp (by simp))

set_option hygiene false in
/-- The theorems of `Std.HashMap` for the map `M`. A map brings `Put m k x m'` for each change: the entry of `k` becomes `x`, and the others stay. -/
macro "map_theorems " M:term : command => do
  let some name := M.raw.find? (·.isIdent) | Lean.Macro.throwUnsupported
  let name : Lean.Ident := ⟨name⟩
  `(
  /-- The same entries in a map of Lean's library. No program runs it. The theorems come from there. -/
  def toExt (m : $M) : Std.ExtHashMap κ ν := .ofList m.toList

  section
  set_option linter.unusedSectionVars false
  variable {m t m' : $M} {j k : κ} {v : ν} {x : Option ν}

  theorem toExt_getElem? : m.toExt[k]? = m[k]? := by
    refine Option.ext fun v => (getElem?_ofList nodup_toList_keys).trans ?_
    rw [getElem?_eq_look]; exact mem_toList_iff_look
  theorem toExt_mem : k ∈ m.toExt ↔ k ∈ m := by rw [← Std.ExtHashMap.isSome_getElem?_iff_mem, toExt_getElem?, isSome_getElem?]
  theorem toExt_contains : m.toExt.contains k = m.contains k := by rw [Bool.eq_iff_iff, contains_iff]; exact toExt_mem
  theorem toExt_getElem {h : k ∈ m.toExt} : m.toExt[k]'h = m[k]'(toExt_mem.mp h) := by
    refine Option.some.inj ?_
    rw [← Std.ExtHashMap.getElem?_eq_some_getElem, toExt_getElem?]; exact getElem?_pos ..
  theorem toExt_getElem! [Inhabited ν] : m.toExt[k]! = m[k]! := by
    rw [Std.ExtHashMap.getElem!_eq_get!_getElem?, toExt_getElem?, getElem!_def]; cases m[k]? <;> rfl
  theorem toExt_getD : m.toExt.getD k v = m.getD k v := by rw [getD_eq, ← toExt_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?]
  theorem toExt_get? : m.toExt.get? k = m.get? k := toExt_getElem?
  theorem toExt_get! [Inhabited ν] : m.toExt.get! k = m.get! k := toExt_getElem!
  theorem toExt_size : m.toExt.size = m.size := by
    have hd := nodup_toList_keys (m := m)
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hd
    exact (Std.ExtHashMap.size_ofList (hd.imp (by simp))).trans length_toList
  theorem toExt_isEmpty : m.toExt.isEmpty = m.isEmpty := by
    rw [Bool.eq_iff_iff, Std.ExtHashMap.isEmpty_iff, Std.ExtHashMap.eq_empty_iff_size_eq_zero, toExt_size]; exact beq_iff_eq.symm

  theorem toExt_getKey? : m.toExt.getKey? k = m.getKey? k := by
    rw [getKey?]; split
    · exact Std.ExtHashMap.getKey?_eq_some (toExt_mem.mpr ‹_›)
    · exact Std.ExtHashMap.getKey?_eq_none (mt toExt_mem.mp ‹_›)
  theorem toExt_getKey {h : k ∈ m.toExt} : m.toExt.getKey k h = m.getKey k (toExt_mem.mp h) := Std.ExtHashMap.getKey_eq h
  theorem toExt_getKeyD : m.toExt.getKeyD k j = m.getKeyD k j := by
    rw [Std.ExtHashMap.getKeyD_eq_getD_getKey?, toExt_getKey?, getKey?, getKeyD]; split <;> rfl
  theorem toExt_getKey! [Inhabited κ] : m.toExt.getKey! k = m.getKey! k := by rw [Std.ExtHashMap.getKey!_eq_getKeyD_default]; exact toExt_getKeyD

  /-- A map of the library that is `m.toExt` except for `k` is that of the changed map. -/
  theorem toExt_put (h : Put m k x m') {s : Std.ExtHashMap κ ν} (hs : ∀ j, s[j]? = if k == j then x else m.toExt[j]?) : s = m'.toExt := by
    refine Std.ExtHashMap.ext_getElem? fun j => ?_
    rw [hs, toExt_getElem?, toExt_getElem?, getElem?_eq_look, getElem?_eq_look]
    by_cases e : k = j
    · subst e; rw [h.self]; simp
    · rw [h.other j (Ne.symm e)]; simp [e]

  theorem toExt_insert : m.toExt.insert k v = (m.insert k v).toExt := toExt_put put_insert fun _ => Std.ExtHashMap.getElem?_insert
  theorem toExt_erase : m.toExt.erase k = (m.erase k).toExt := toExt_put put_erase fun _ => Std.ExtHashMap.getElem?_erase
  theorem toExt_alter {f : Option ν → Option ν} : m.toExt.alter k f = (m.alter k f).toExt :=
    toExt_put put_alter fun _ => by rw [Std.ExtHashMap.getElem?_alter, toExt_getElem?]
  theorem toExt_modify {f : ν → ν} : m.toExt.modify k f = (m.modify k f).toExt :=
    toExt_put put_modify fun _ => by rw [Std.ExtHashMap.getElem?_modify, toExt_getElem?]
  /-- `upsert` is no function of `Std.HashMap`. -/
  theorem toExt_upsert {f : Option ν → ν} : m.toExt.alter k (some <| f ·) = (m.upsert k f).toExt :=
    toExt_put put_upsert fun _ => by rw [Std.ExtHashMap.getElem?_alter, toExt_getElem?]
  theorem toExt_insertIfNew' (h : Put m k (some (m[k]?.getD v)) m') : m.toExt.insertIfNew k v = m'.toExt :=
    toExt_put h fun j => by
      rw [Std.ExtHashMap.getElem?_insertIfNew, ← toExt_getElem?]
      by_cases e : k = j
      · subst e
        by_cases hk : k ∈ m.toExt
        · simp [hk, Std.ExtHashMap.getElem?_eq_some_getElem hk]
        · simp [hk, Std.ExtHashMap.getElem?_eq_none hk]
      · simp [e]
  theorem toExt_insertIfNew : m.toExt.insertIfNew k v = (m.insertIfNew k v).toExt := toExt_insertIfNew' (put_insertIfNew (m := m) (k := k) (v := v))
  theorem toExt_containsThenInsert : m.toExt.containsThenInsert k v = ((m.containsThenInsert k v).1, (m.containsThenInsert k v).2.toExt) :=
    Prod.ext (Std.ExtHashMap.containsThenInsert_fst.trans toExt_contains) (Std.ExtHashMap.containsThenInsert_snd.trans toExt_insert)
  theorem toExt_containsThenInsertIfNew : m.toExt.containsThenInsertIfNew k v = ((m.containsThenInsertIfNew k v).1, (m.containsThenInsertIfNew k v).2.toExt) :=
    Prod.ext (Std.ExtHashMap.containsThenInsertIfNew_fst.trans toExt_contains) (Std.ExtHashMap.containsThenInsertIfNew_snd.trans toExt_insertIfNew)
  theorem toExt_getThenInsertIfNew? : m.toExt.getThenInsertIfNew? k v = ((m.getThenInsertIfNew? k v).1, (m.getThenInsertIfNew? k v).2.toExt) :=
    Prod.ext (Std.ExtHashMap.getThenInsertIfNew?_fst.trans (toExt_get?.trans (getThenInsertIfNew?_fst (v := v)).symm))
      (Std.ExtHashMap.getThenInsertIfNew?_snd.trans (toExt_insertIfNew' (put_getThenInsertIfNew? (m := m) (k := k) (v := v))))

  theorem toExt_emptyWithCapacity {n : Nat} : Std.ExtHashMap.emptyWithCapacity n = (emptyWithCapacity n : $M).toExt := Std.ExtHashMap.ext_getElem? fun k => by
    rw [toExt_getElem?, getElem?_eq_look, look_emptyWithCapacity, Std.ExtHashMap.emptyWithCapacity_eq, Std.ExtHashMap.getElem?_empty]
  theorem toExt_empty : (∅ : Std.ExtHashMap κ ν) = (∅ : $M).toExt := Std.ExtHashMap.ext_getElem? fun k => by
    rw [toExt_getElem?, getElem?_eq_look, Std.ExtHashMap.getElem?_empty]; exact look_emptyWithCapacity.symm

  theorem insertMany_list {l : List (κ × ν)} : m.insertMany l = l.foldl (fun m p => m.insert p.1 p.2) m := by simp [insertMany]
  theorem insertMany_array {xs : Array (κ × ν)} : m.insertMany xs = m.insertMany xs.toList := by simp [insertMany]
  theorem toExt_insertMany {l : List (κ × ν)} : m.toExt.insertMany l = (m.insertMany l).toExt := by
    rw [insertMany_list]
    induction l generalizing m with
    | nil => exact Std.ExtHashMap.insertMany_nil
    | cons p l ih => rw [Std.ExtHashMap.insertMany_cons, toExt_insert, ih, List.foldl_cons]
  theorem toExt_ofList {l : List (κ × ν)} : Std.ExtHashMap.ofList l = (ofList l : $M).toExt := by
    rw [Std.ExtHashMap.ofList_eq_insertMany_empty, toExt_empty, toExt_insertMany]; rfl

  theorem toExt_filter {p : κ → ν → Bool} : m.toExt.filter p = (m.filter p).toExt := by
    have e : m.filter p = ofList (m.toList.filter fun q => p q.1 q.2) := by
      rw [filter, fold_eq_foldl_toList, ofList, insertMany_list, List.foldl_filter]
    rw [e, ← toExt_ofList]
    refine Std.ExtHashMap.ext_getElem? fun k => Option.ext fun v => ?_
    rw [Std.ExtHashMap.getElem?_filter', getElem?_ofList (nodup_toList_keys.sublist (List.filter_sublist.map _)), List.mem_filter, Option.filter_eq_some_iff,
      toExt, getElem?_ofList nodup_toList_keys]
  theorem toExt_union : m.toExt ∪ t.toExt = (m ∪ t).toExt := by
    have e : m ∪ t = m.insertMany t.toList := by show m.insertMany t = _; simp only [insertMany, forIn_eq_forIn_toList]
    rw [e, ← toExt_insertMany]
    refine Std.ExtHashMap.ext_getElem? fun k => ?_
    rw [Std.ExtHashMap.getElem?_union]
    have hd := nodup_toList_keys (m := t)
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hd
    cases h : t.toExt[k]? with
    | some v => exact (Std.ExtHashMap.getElem?_insertMany_list_of_mem BEq.rfl (hd.imp (by simp)) ((getElem?_ofList nodup_toList_keys).mp h)).symm
    | none =>
      refine (Std.ExtHashMap.getElem?_insertMany_list_of_contains_eq_false ?_).symm
      rw [List.contains_eq_mem, decide_eq_false_iff_not]
      intro hk
      obtain ⟨⟨k', v⟩, hv, rfl⟩ := List.mem_map.mp hk
      rw [toExt, (getElem?_ofList nodup_toList_keys).mpr hv] at h; cases h
  theorem toExt_inter : m.toExt ∩ t.toExt = (m ∩ t).toExt := by
    refine .trans ?_ toExt_filter
    refine Std.ExtHashMap.ext_getElem? fun k => ?_
    rw [Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_filter']
    simp only [toExt_mem, ← contains_iff]
    cases h : t.contains k <;> cases m.toExt[k]? <;> simp [Option.filter, h, ← contains_iff]
  theorem toExt_diff : m.toExt \ t.toExt = (m \ t).toExt := by
    refine .trans ?_ toExt_filter
    refine Std.ExtHashMap.ext_getElem? fun k => ?_
    rw [Std.ExtHashMap.getElem?_filter']
    refine Std.ExtHashMap.get?_diff.trans ?_
    show (if k ∈ t.toExt then none else m.toExt[k]?) = _
    simp only [toExt_mem, ← contains_iff]
    cases h : t.contains k <;> cases m.toExt[k]? <;> simp [Option.filter, h, ← contains_iff]
  end

  mirror_theorems $M from Std.ExtHashMap κ ν, Std.HashMap by toExt using [toExt_getElem?, toExt_mem, toExt_contains, toExt_getElem, toExt_getElem!, toExt_getD, toExt_get?, toExt_get!, toExt_size, toExt_isEmpty,
    toExt_getKey?, toExt_getKey, toExt_getKeyD, toExt_getKey!, toExt_insert, toExt_erase, toExt_alter, toExt_modify, toExt_insertIfNew, toExt_containsThenInsert,
    toExt_containsThenInsertIfNew, toExt_getThenInsertIfNew?, toExt_emptyWithCapacity, toExt_empty, toExt_insertMany, toExt_ofList, toExt_filter, toExt_union, toExt_inter, toExt_diff]

  section
  set_option linter.unusedSectionVars false
  variable {m : $M} {j k : κ} {v : ν}

  @[simp] theorem containsThenInsert_snd : (m.containsThenInsert k v).2 = m.insert k v := rfl
  theorem containsThenInsert_fst : (m.containsThenInsert k v).1 = m.contains k := rfl
  theorem containsThenInsertIfNew_fst : (m.containsThenInsertIfNew k v).1 = m.contains k := rfl
  @[simp] theorem containsThenInsertIfNew_snd : (m.containsThenInsertIfNew k v).2 = m.insertIfNew k v := rfl
  @[simp, grind =] theorem getElem?_getThenInsertIfNew? : (m.getThenInsertIfNew? k v).2[j]? = (m.insertIfNew k v)[j]? := by
    rw [← toExt_getElem?, ← toExt_getElem?, ← toExt_insertIfNew, toExt_insertIfNew' (put_getThenInsertIfNew? (m := m) (k := k) (v := v))]

  @[simp, grind =] theorem mem_getThenInsertIfNew? : j ∈ (m.getThenInsertIfNew? k v).2 ↔ j ∈ m.insertIfNew k v := by
    rw [← toExt_mem, ← toExt_mem, ← toExt_insertIfNew, toExt_insertIfNew' (put_getThenInsertIfNew? (m := m) (k := k) (v := v))]
  @[simp, grind =] theorem size_getThenInsertIfNew? : (m.getThenInsertIfNew? k v).2.size = (m.insertIfNew k v).size := by
    rw [← toExt_size, ← toExt_size, ← toExt_insertIfNew, toExt_insertIfNew' (put_getThenInsertIfNew? (m := m) (k := k) (v := v))]

  /-! `upsert` is ours. -/

  @[grind =] theorem getElem?_upsert {f : Option ν → ν} : (m.upsert k f)[j]? = if k == j then some (f m[k]?) else m[j]? := by
    rw [← toExt_getElem?, ← toExt_upsert, Std.ExtHashMap.getElem?_alter, toExt_getElem?, toExt_getElem?]
  @[simp, grind =] theorem getElem?_upsert_self {f : Option ν → ν} : (m.upsert k f)[k]? = some (f m[k]?) := by rw [getElem?_upsert]; simp
  @[simp, grind =] theorem mem_upsert {f : Option ν → ν} : j ∈ m.upsert k f ↔ k == j ∨ j ∈ m := by
    rw [← isSome_getElem?, ← isSome_getElem?, getElem?_upsert]; split <;> simp_all
  @[grind =] theorem size_upsert {f : Option ν → ν} : (m.upsert k f).size = if k ∈ m then m.size else m.size + 1 := by
    have h := (put_upsert (m := m) (k := k) (f := f)).size
    rw [← getElem?_eq_look] at h
    split
    · rw [isSome_getElem?.mpr ‹_›] at h; simpa using h
    · rw [Bool.eq_false_iff.mpr (mt isSome_getElem?.mp ‹_›)] at h; simpa using h

  /-! ## No entries

  Lean's `ExtHashMap` says `m = ∅` in place of `m.isEmpty`. -/

  attribute [simp, grind =] size_emptyWithCapacity length_toList
  @[simp, grind =] theorem getElem?_emptyWithCapacity {n : Nat} : (emptyWithCapacity n : $M)[k]? = none := getElem?_eq_look.trans look_emptyWithCapacity
  @[simp, grind .] theorem not_mem_emptyWithCapacity {n : Nat} : ¬ k ∈ (emptyWithCapacity n : $M) := by rw [← isSome_getElem?, getElem?_emptyWithCapacity]; simp
  theorem isEmpty_eq_size_eq_zero : m.isEmpty = (m.size == 0) := rfl
  theorem isEmpty_iff_forall_not_mem : m.isEmpty = true ↔ ∀ k, ¬ k ∈ m := by
    rw [← toExt_isEmpty, Std.ExtHashMap.isEmpty_iff, Std.ExtHashMap.eq_empty_iff_forall_not_mem]; simp only [toExt_mem]
  theorem contains_eq_false_iff_not_mem : m.contains k = false ↔ ¬ k ∈ m := by rw [← Bool.not_eq_true, contains_iff]
  theorem not_mem_of_isEmpty (h : m.isEmpty = true) : ¬ k ∈ m := isEmpty_iff_forall_not_mem.mp h k
  theorem contains_of_isEmpty (h : m.isEmpty = true) : m.contains k = false := contains_eq_false_iff_not_mem.mpr (not_mem_of_isEmpty h)
  theorem getElem?_of_isEmpty (h : m.isEmpty = true) : m[k]? = none := getElem?_eq_none (not_mem_of_isEmpty h)
  theorem contains_emptyWithCapacity {n : Nat} : (emptyWithCapacity n : $M).contains k = false := contains_eq_false_iff_not_mem.mpr not_mem_emptyWithCapacity
  theorem isEmpty_emptyWithCapacity {n : Nat} : (emptyWithCapacity n : $M).isEmpty = true := isEmpty_iff_forall_not_mem.mpr fun _ => not_mem_emptyWithCapacity
  theorem isEmpty_eq_false_iff_exists_mem : m.isEmpty = false ↔ ∃ k, k ∈ m := by rw [← Bool.not_eq_true, isEmpty_iff_forall_not_mem]; simp
  @[simp, grind =] theorem isEmpty_empty : (∅ : $M).isEmpty = true := isEmpty_iff_forall_not_mem.mpr fun _ => not_mem_empty
  @[simp, grind =] theorem isEmpty_insert : (m.insert k v).isEmpty = false := isEmpty_eq_false_iff_exists_mem.mpr ⟨k, mem_insert_self (m := m) (k := k) (v := v)⟩
  @[simp, grind =] theorem isEmpty_insertIfNew : (m.insertIfNew k v).isEmpty = false := isEmpty_eq_false_iff_exists_mem.mpr ⟨k, mem_insertIfNew_self (m := m) (k := k) (v := v)⟩

  /-! ## The entries in order

  A theorem here depends on the order, so it can't come from a map that has none. -/

  @[simp, grind =] theorem mem_toList_iff_getElem?_eq_some : (k, v) ∈ m.toList ↔ m[k]? = some v := by rw [getElem?_eq_look]; exact mem_toList_iff_look
  theorem distinct_keys_toList : m.toList.Pairwise fun a b => (a.1 == b.1) = false := by
    have hd := nodup_toList_keys (m := m)
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hd
    exact hd.imp (by simp)
  @[simp, grind _=_] theorem map_fst_toList_eq_keys : m.toList.map Prod.fst = m.keys := rfl
  theorem isEmpty_toList : m.toList.isEmpty = m.isEmpty := by rw [isEmpty_eq_size_eq_zero, ← length_toList]; cases m.toList <;> rfl
  theorem isEmpty_keys : m.keys.isEmpty = m.isEmpty := by rw [← isEmpty_toList, keys]; cases m.toList <;> rfl
  theorem toList_emptyWithCapacity {n : Nat} : (emptyWithCapacity n : $M).toList = [] := List.isEmpty_iff.mp (isEmpty_toList.trans isEmpty_emptyWithCapacity)
  theorem toList_empty : (∅ : $M).toList = [] := List.isEmpty_iff.mp (isEmpty_toList.trans isEmpty_empty)
  theorem keys_empty : (∅ : $M).keys = [] := List.isEmpty_iff.mp (isEmpty_keys.trans isEmpty_empty)
  theorem size_toArray : m.toArray.size = m.size := by rw [← Array.length_toList, toList_toArray, length_toList]
  theorem nodup_keys : m.keys.Nodup := nodup_toList_keys
  theorem distinct_keys : m.keys.Pairwise fun a b => (a == b) = false := (List.nodup_iff_pairwise_ne.mp nodup_keys).imp (by simp)
  @[simp, grind =] theorem mem_keys : k ∈ m.keys ↔ k ∈ m := by
    rw [← isSome_getElem?, Option.isSome_iff_exists, keys, List.mem_map]
    constructor
    · rintro ⟨⟨y, v⟩, h, rfl⟩; exact ⟨v, mem_toList_iff_getElem?_eq_some.mp h⟩
    · rintro ⟨v, h⟩; exact ⟨(k, v), mem_toList_iff_getElem?_eq_some.mpr h, rfl⟩
  @[simp, grind =] theorem contains_keys : m.keys.contains k = m.contains k := by rw [Bool.eq_iff_iff, contains_iff, ← mem_keys]; simp
  @[simp, grind =] theorem length_keys : m.keys.length = m.size := (List.length_map ..).trans length_toList
  @[simp] theorem toList_keysArray : m.keysArray.toList = m.keys := by
    rw [keysArray, fold_eq_foldl_toList, ← List.foldl_map (f := fun p : κ × ν => p.1) (g := fun (a : Array κ) x => a.push x), List.foldl_push_eq_append']; simp
  @[simp] theorem size_keysArray : m.keysArray.size = m.size := by rw [← Array.length_toList, toList_keysArray, length_keys]
  @[simp] theorem mem_keysArray : k ∈ m.keysArray ↔ k ∈ m := by rw [← Array.mem_toList_iff, toList_keysArray, mem_keys]
  @[simp] theorem toList_valuesArray : m.valuesArray.toList = m.values := by
    rw [valuesArray, fold_eq_foldl_toList, ← List.foldl_map (f := fun p : κ × ν => p.2) (g := fun (a : Array ν) x => a.push x), List.foldl_push_eq_append']; simp [values]

  variable {p : κ → ν → Bool}

  theorem any_eq_true_iff_exists_mem_getElem : m.any p = true ↔ ∃ (a : κ) (h : a ∈ m), p a (m[a]'h) = true := by
    rw [any, forIn_eq_forIn_toList]
    have : ∀ l : List (κ × ν), Id.run (forIn l false fun q _ => pure (if p q.1 q.2 then .done true else .yield false)) = l.any fun q => p q.1 q.2 := by
      intro l
      induction l with
      | nil => rfl
      | cons q l ih => rw [List.forIn_cons, List.any_cons]; cases h : p q.1 q.2 <;> simp_all
    rw [this, List.any_eq_true]
    constructor
    · rintro ⟨⟨x, v⟩, h, hp⟩
      obtain ⟨hm, rfl⟩ := getElem?_eq_some_iff.mp (mem_toList_iff_getElem?_eq_some.mp h)
      exact ⟨x, hm, hp⟩
    · rintro ⟨x, h, hp⟩; exact ⟨(x, m[x]), mem_toList_iff_getElem?_eq_some.mpr (getElem?_pos ..), hp⟩
  theorem any_eq_false_iff_forall_mem_getElem : m.any p = false ↔ ∀ (a : κ) (h : a ∈ m), p a (m[a]'h) = false := by
    rw [← Bool.not_eq_true, any_eq_true_iff_exists_mem_getElem]; simp
  theorem all_eq_true_iff_forall_mem_getElem : m.all p = true ↔ ∀ (a : κ) (h : a ∈ m), p a (m[a]'h) = true := by
    rw [all, Bool.not_eq_true', any_eq_false_iff_forall_mem_getElem]; simp
  theorem all_eq_false_iff_exists_mem_getElem : m.all p = false ↔ ∃ (a : κ) (h : a ∈ m), p a (m[a]'h) = false := by
    rw [← Bool.not_eq_true, all_eq_true_iff_forall_mem_getElem]; simp

  /-! ## Lists of entries -/

  theorem insert_eq_insert {p : κ × ν} : Insert.insert p m = m.insert p.1 p.2 := rfl
  theorem singleton_eq_insert {p : κ × ν} : ({p} : $M) = (∅ : $M).insert p.1 p.2 := rfl
  theorem insertMany_nil : m.insertMany [] = m := by simp [insertMany]
  theorem insertMany_cons {l : List (κ × ν)} : m.insertMany ((k, v) :: l) = (m.insert k v).insertMany l := by simp [insertMany]
  theorem insertMany_list_singleton : m.insertMany [(k, v)] = m.insert k v := by simp [insertMany]
  theorem insertMany_append {l₁ l₂ : List (κ × ν)} : m.insertMany (l₁ ++ l₂) = (m.insertMany l₁).insertMany l₂ := by simp [insertMany]
  theorem ofList_nil : ofList ([] : List (κ × ν)) = (∅ : $M) := insertMany_nil
  theorem ofList_singleton : ofList [(k, v)] = (∅ : $M).insert k v := insertMany_list_singleton
  theorem ofList_cons {l : List (κ × ν)} : ofList ((k, v) :: l) = ((∅ : $M).insert k v).insertMany l := insertMany_cons
  theorem ofList_eq_insertMany_empty {l : List (κ × ν)} : ofList l = (∅ : $M).insertMany l := rfl
  end

  grind_pattern size_le_size_insertMany_list => (insertMany m l).size
  grind_pattern size_insertMany_list_le => (insertMany m l).size
  grind_pattern size_ofList_le => (ofList l : $M).size
  grind_pattern size_filter_le_size => (m.filter f).size
  attributes_from Std.HashMap for $name

  -- A proof about a program needs the laws only. Without this, Lean may compute with the bytes of a map when it compares two terms, which takes forever.
  set_option allowUnsafeReducibility true in
  attribute [irreducible] emptyWithCapacity get? contains getD size insert upsert erase alter insertIfNew modify getThenInsertIfNew? toList fold)

end Flat
