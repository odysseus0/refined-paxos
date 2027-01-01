module

public import Flat.MapOps
public import Flat.Shift

@[expose] public section

/-! # Erasing from sets and maps

`Flat.Shift` has the idea and its proof, on a table that is a function. Here it runs on machine words. The key in the hole is not cleared until the
end, so each step copies one key, with the value that stands in front of it in a map, and nothing else. -/

open Flat Flat.Probe

namespace Flat.Table

variable {α ε : Type} [Flat α] [Load ε]

/-- The table with a hole in slot `i`, whatever words are there. -/
abbrev Slots (α : Type) [Flat α] := Nat → Option (Key α)

theorem slot_writeWords {b : ByteArray} (hs : Shape α ε b) {i : Nat} (hi : i < cap α ε b) {g : (i : Nat) → i < words α → UInt64} (j : Nat) :
    slot α ε (writeWords g b (slotOff α ε i)) j =
      if j = i then (if (Vector.ofFn fun k => g k.1 k.2) = zero α then none else some (Vector.ofFn fun k => g k.1 k.2)) else slot α ε b j := by
  split
  · rename_i e; subst e
    have : keyAt α (writeWords g b (slotOff α ε j)) (slotOff α ε j) = Vector.ofFn fun k => g k.1 k.2 := by
      apply Vector.ext; intro k hk
      simp only [keyAt, Vector.getElem_ofFn]
      rw [W_writeWords (hs.slot_le hi), dite_eq_left (by omega)]; congr 1; omega
    unfold slot; rw [this]
  · rename_i e
    have := slotOff_disj (α := α) (ε := ε) e
    exact slot_congr fun k h1 h2 => by rw [W_writeWords (hs.slot_le hi), dite_eq_right (by omega)]

theorem loadAt_writeWords {b : ByteArray} (hs : Shape α ε b) {i : Nat} (hi : i < cap α ε b) {g : (i : Nat) → i < words α → UInt64} (j : Nat) :
    loadAt α ε (writeWords g b (slotOff α ε i)) j = loadAt α ε b j :=
  loadAt_congr fun n hn => by
    have := load_slot_disj (α := α) (ε := ε) (i := j) (j := i)
    rw [W_writeWords (hs.slot_le hi), dite_eq_right (by omega)]

theorem slot_clear {b : ByteArray} (hs : Shape α ε b) {i : Nat} (hi : i < cap α ε b) :
    slot α ε (writeWords (fun _ (_ : _ < words α) => 0) b (slotOff α ε i)) = clr (slot α ε b) i := by
  funext j; rw [slot_writeWords hs hi]; simp [clr, zero]

theorem slot_copy {b : ByteArray} (hs : Shape α ε b) {i j : Nat} (hi : i < cap α ε b) {k : Key α} (hj : slot α ε b j = some k) :
    slot α ε (writeWords (fun n (_ : n < words α) => W b (slotOff α ε j + n)) b (slotOff α ε i)) = put (slot α ε b) i k := by
  obtain ⟨h1, h2⟩ := slot_eq_some.mp hj
  have h1 : (Vector.ofFn fun n : Fin (words α) => W b (slotOff α ε j + n.1)) = k := h1
  funext n; rw [slot_writeWords hs hi]; simp only [h1, h2, ite_false, put]

/-- The load and the key of slot `j` go to slot `i`. -/
def copySlot (α ε : Type) [Flat α] [Load ε] (b : ByteArray) (i j : Nat) : ByteArray :=
  let c := writeWords (fun n (_ : n < words α) => W b (slotOff α ε j + n)) b (slotOff α ε i)
  putLoad α ε (fun n _ => W c (loadOff α ε j + n)) c i

theorem copySlot_spec {b : ByteArray} (hs : Shape α ε b) {i j : Nat} (hi : i < cap α ε b) {k : Key α} (hj : slot α ε b j = some k) :
    (copySlot α ε b i j).size = b.size ∧ (∀ n < 2, W (copySlot α ε b i j) n = W b n) ∧ slot α ε (copySlot α ε b i j) = put (slot α ε b) i k ∧
      ∀ n, loadAt α ε (copySlot α ε b i j) n = loadAt α ε b (if n = i then j else n) := by
  have h1 := slot_copy hs hi hj
  have h2 := loadAt_writeWords hs hi (g := fun n _ => W b (slotOff α ε j + n))
  have h3 : ∀ n < 2, W (writeWords (fun n (_ : n < words α) => W b (slotOff α ε j + n)) b (slotOff α ε i)) n = W b n := fun n hn => by
    rw [W_writeWords (hs.slot_le hi), dite_eq_right (by have := two_le_slotOff (α := α) (ε := ε) (i := i); omega)]
  have hz : (writeWords (fun n (_ : n < words α) => W b (slotOff α ε j + n)) b (slotOff α ε i)).size = b.size := size_writeWords
  unfold copySlot
  generalize writeWords _ b _ = c at *
  obtain ⟨h4, h5, h6⟩ := putLoad_spec (hs.congr hz) (g := fun n _ => W c (loadOff α ε j + n)) (i := i) (by rw [cap_congr hz]; exact Nat.le_of_lt hi)
  refine ⟨size_putLoad.trans hz, fun n hn => (h4 n hn).trans (h3 n hn), (funext h5).trans h1, fun n => ?_⟩
  rw [h6]
  split
  · exact h2 j
  · exact h2 n

/-- `x` was in slot `i` or one before it, and the keys up to slot `j` are all right. -/
structure Gap (ε : Type) [Load ε] (a : ByteArray) (x : α) (b : ByteArray) (i j : Nat) : Prop where
  size : b.size = a.size
  was : Has (cap α ε a) (slot α ε a) (enc x)
  head : ∀ i < 2, W b i = W a i
  hole : Hole hashKey (cap α ε a) (clr (slot α ε b) i) i j
  has : ∀ k, Has (cap α ε a) (clr (slot α ε b) i) k ↔ Has (cap α ε a) (slot α ε a) k ∧ k ≠ enc x
  used : Probe.used (clr (slot α ε b) i) (cap α ε a) + 1 = Probe.used (slot α ε a) (cap α ε a)
  load : ∀ n < cap α ε a, ∀ y : α, clr (slot α ε b) i n = some (enc y) → loadAt α ε b n = loadAt α ε a (idx ε a y)
  last : loadAt α ε b (cap α ε a) = loadAt α ε a (cap α ε a)

theorem Gap.start {a : ByteArray} (h : WF α ε a) {x : α} {i : Nat} (hi : i < cap α ε a) (hx : slot α ε a i = some (enc x)) :
    Gap ε a x a i (at' (cap α ε a) i 1) := by
  have hb := h.toBody
  have hn : slot α ε a i ≠ none := by simp [hx]
  refine ⟨rfl, ⟨i, hi, hx⟩, fun _ _ => rfl, hb.good.hole hi hn hb.exists_free, fun k => has_clr hb.good hi hx, ?_,
    fun n hn y e => by rw [idx_eq hb hn (show slot α ε a n = some (enc y) by unfold clr at e; split at e <;> simp_all)], rfl⟩
  have := used_clr (n := cap α ε a) hn
  rwa [ite_eq_left hi] at this

/-- The key in slot `j` stays. -/
theorem Gap.keep {a b : ByteArray} {x : α} {i j : Nat} (h : Gap ε a x b i j) {k : Key α} (hj : clr (slot α ε b) i j = some k) {d m : Nat}
    (hd : d < cap α ε a) (hdj : at' (cap α ε a) (hashKey k) d = j) (hm : m < cap α ε a) (hmj : at' (cap α ε a) i m = j) (hlt : d < m) :
    Gap ε a x b i (at' (cap α ε a) j 1) :=
  ⟨h.size, h.was, h.head, h.hole.keep hj hd hdj hm hmj hlt, h.has, h.used, h.load, h.last⟩

/-- The key in slot `j` moves into the hole. -/
theorem Gap.move {a b c : ByteArray} {x : α} {i j : Nat} (ha : Shape α ε a) (h : Gap ε a x b i j) (hj' : j < cap α ε a) {k : Key α} (hj : clr (slot α ε b) i j = some k) {d m : Nat}
    (hd : d < cap α ε a) (hdj : at' (cap α ε a) (hashKey k) d = j) (hm : m < cap α ε a) (hmj : at' (cap α ε a) i m = j) (hle : m ≤ d)
    (hc : c = copySlot α ε b i j) : clr (slot α ε c) j = shift (clr (slot α ε b) i) i j k ∧ Gap ε a x c j (at' (cap α ε a) j 1) := by
  have hb : Shape α ε b := ha.congr h.size
  have hcap : cap α ε b = cap α ε a := cap_congr h.size
  have hi := h.hole.lt
  have hij : i ≠ j := fun e => by simp [clr, e] at hj
  have hj1 : slot α ε b j = some k := by simpa [clr, hij.symm] using hj
  obtain ⟨hz, hh, hq, hl⟩ := copySlot_spec hb (by rw [hcap]; exact hi) hj1
  rw [← hc] at hz hh hq hl
  have hs : clr (slot α ε c) j = shift (clr (slot α ε b) i) i j k := by
    rw [hq]
    funext n; simp only [shift, clr, put]; repeat' split
    all_goals simp_all
  refine ⟨hs, hz.trans h.size, h.was, fun n hn => (hh n hn).trans (h.head n hn), ?_, fun k' => ?_, ?_, fun n hn y e => ?_, ?_⟩
  · rw [hs]; exact h.hole.move hj hd hdj hm hmj hle
  · rw [hs, has_shift hi hj' hij h.hole.hole hj, h.has]
  · rw [hs, used_shift hi hj' hij h.hole.hole hj, h.used]
  · rw [hs] at e
    have hnj : n ≠ j := fun e' => by simp [shift, clr, e'] at e
    rw [hl]
    split
    · rename_i hni; subst hni
      exact h.load j hj' y (by rw [hj]; simpa [shift, clr, hnj, put] using e)
    · rename_i hni
      exact h.load n hn y (by simpa [shift, clr, hnj, put, hni] using e)
  · rw [hl, ite_eq_right (by omega)]; exact h.last

/-- What erasing `x` does. -/
structure Erased (ε : Type) [Load ε] (b : ByteArray) (x : α) (b' : ByteArray) : Prop where
  wf : WF α ε b'
  mem : ∀ y : α, Mem ε b' y ↔ y ≠ x ∧ Mem ε b y
  num_old : Mem ε b x → num α ε b' + 1 = num α ε b
  num_new : ¬ Mem ε b x → num α ε b' = num α ε b
  /-- each key keeps its load -/
  load : ∀ y : α, y ≠ x → Mem ε b y → loadAt α ε b' (idx ε b' y) = loadAt α ε b (idx ε b y)

theorem Erased.same {b : ByteArray} (h : WF α ε b) {x : α} (hm : ¬ Mem ε b x) : Erased ε b x b :=
  ⟨h, fun _ => ⟨fun hy => ⟨fun e => hm (e ▸ hy), hy⟩, fun h => h.2⟩, fun h' => absurd h' hm, fun _ => rfl, fun _ _ _ => rfl⟩

theorem erase_zero {b : ByteArray} (h : WF α ε b) {x : α} (hx : enc x = zero α) (hm : Mem ε b x) : Erased ε b x (setW b 1 0) := by
  have hs := h.toBody.toShape
  have h8 := hs.size
  have hz : (setW b 1 0).size = b.size := by simp
  have hc := cap_congr (α := α) (ε := ε) hz
  have hf : slot α ε (setW b 1 0) = slot α ε b := funext (slot_setW hs (by decide) _)
  have h1 : W (setW b 1 0) 1 = 0 := by rw [W_setW _ (by omega)]; rfl
  have h0 : W (setW b 1 0) 0 = W b 0 := by rw [W_setW _ (by omega)]; rfl
  refine ⟨⟨h.toBody.congr hz fun j => congrFun hf j, by rw [h0, hc, hf]; exact h.count, fun h => absurd h1 h⟩, fun y => ?_, fun _ => ?_, fun h => absurd hm h,
    fun y _ _ => by rw [loadAt_setW hs (by decide), idx_congr hz (congrFun hf)]⟩
  · unfold Mem
    rw [h1, hc, hf]
    by_cases hy : enc y = zero α
    · simp [hx, show y = x from enc_inj (hy.trans hx.symm)]
    · simp only [hy, ite_false]
      exact ⟨fun h => ⟨fun e => hy (e ▸ hx), h⟩, fun h => h.2⟩
  · have hm : W b 1 ≠ 0 := by simpa [Mem, hx] using hm
    simp [num, h1, hc, hf, hm]

/-- When slot `j` is free, clearing the hole makes it a table again. -/
theorem Gap.done {a b c : ByteArray} {x : α} {i j : Nat} (ha : WF α ε a) (h : Gap ε a x b i j) (hx : enc x ≠ zero α) (hj : clr (slot α ε b) i j = none)
    (hc : c = setW (writeWords (fun _ (_ : _ < words α) => 0) b (slotOff α ε i)) 0 (W a 0 - 1)) :
    slot α ε c = clr (slot α ε b) i ∧ Erased ε a x c := by
  have hb : Shape α ε b := ha.toBody.toShape.congr h.size
  have hcap : cap α ε b = cap α ε a := cap_congr h.size
  have hi : i < cap α ε b := by rw [hcap]; exact h.hole.lt
  have h8 := hb.size
  have hz : c.size = a.size := by rw [hc, size_setW, size_writeWords, h.size]
  have hb1 : Shape α ε (writeWords (fun _ (_ : _ < words α) => 0) b (slotOff α ε i)) := hb.congr size_writeWords
  have hs : slot α ε c = clr (slot α ε b) i := by rw [hc, ← slot_clear hb hi]; exact funext (slot_setW hb1 (by decide) _)
  have hcc : cap α ε c = cap α ε a := cap_congr hz
  have hW : ∀ n < 2, W c n = if n = 0 then W a 0 - 1 else W a n := fun n hn => by
    rw [hc, W_setW _ (by rw [size_writeWords]; omega), W_writeWords (hb.slot_le hi), dite_eq_right (by have := two_le_slotOff (α := α) (ε := ε) (i := i); omega), h.head n hn]
  have h1 : W c 1 = W a 1 := hW 1 (by decide)
  have hu := h.used
  have hf := ha.toBody.free
  have hm : Mem ε a x := by rw [Mem, ite_eq_right hx]; exact h.was
  have hl : ∀ n, loadAt α ε c n = loadAt α ε b n := fun n => by rw [hc, loadAt_setW hb1 (by decide), loadAt_writeWords hb hi]
  refine ⟨hs, ⟨⟨⟨ha.toBody.toShape.congr hz, ?_, ?_, ?_⟩, ?_, by rw [h1]; exact ha.flag⟩, fun y => ?_, fun _ => ?_, fun hn => absurd hm hn, fun y hy hy' => ?_⟩⟩
  · rw [hcc, hs]; exact h.hole.good hj
  · rw [hcc, hs]; omega
  · rw [hcc, hs]; exact fun k hk => ha.toBody.valid k ((h.has k).mp hk).1
  · rw [hcc, hs, hW 0 (by decide), ite_eq_left rfl, ha.count, ← hu, UInt64.ofNat_add]; exact UInt64.add_sub_cancel ..
  · unfold Mem
    rw [h1, hcc, hs, h.has]
    by_cases hy : enc y = zero α
    · simp only [hy, ite_true]; exact ⟨fun h => ⟨fun e => hx (e ▸ hy), h⟩, fun h => h.2⟩
    · simp only [hy, ite_false]
      exact ⟨fun h => ⟨fun e => h.2 (e ▸ rfl), h.1⟩, fun h => ⟨h.2, fun e => h.1 (enc_inj e)⟩⟩
  · unfold num; rw [h1, hcc, hs]; omega
  · rw [hl]
    by_cases h0 : enc y = zero α
    · rw [idx_zero h0, idx_zero h0, hcc]; exact h.last
    · obtain ⟨n, hn, e⟩ := (h.has (enc y)).mpr ⟨(mem_has hy').resolve_left h0, fun e => hy (enc_inj e)⟩
      have hb' : Body α ε c := ⟨ha.toBody.toShape.congr hz, by rw [hcc, hs]; exact h.hole.good hj, by rw [hcc, hs]; omega,
        by rw [hcc, hs]; exact fun k hk => ha.toBody.valid k ((h.has k).mp hk).1⟩
      rw [idx_eq hb' (by rw [hcc]; exact hn) (by rw [hs]; exact e)]
      exact h.load n hn y e

/-! ## On machine words -/

/-- How far it is from slot `x` to slot `y`, going forward. -/
theorem toward {b : ByteArray} (hs : Shape α ε b) (hf : b.size < USize.size) (x : USize) {y : USize} (hy : y.toNat < cap α ε b) :
    ((y - x) &&& maskOf α ε b).toNat < cap α ε b ∧ at' (cap α ε b) x.toNat ((y - x) &&& maskOf α ε b).toNat = y.toNat := by
  rw [and_mask hs hf]
  refine ⟨Nat.mod_lt _ hs.cap_pos, ?_⟩
  obtain ⟨k, hk⟩ := hs.pow
  have hlt : 2 ^ k < 2 ^ System.Platform.numBits := by rw [← hk]; exact (hs.lt hf).2.1
  have hdvd : cap α ε b ∣ 2 ^ System.Platform.numBits := by
    rw [hk]; exact Nat.pow_dvd_pow 2 (Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mp hlt))
  have h1 : (x.toNat + (y - x).toNat) % 2 ^ System.Platform.numBits = y.toNat := by
    rw [← USize.toNat_add]; congr 1; rw [USize.add_comm, USize.sub_add_cancel]
  rw [at', Nat.add_mod_mod, ← Nat.mod_mod_of_dvd _ hdvd, h1, Nat.mod_eq_of_lt hy]

theorem maskOf_congr {b c : ByteArray} (h : c.size = b.size) : maskOf α ε c = maskOf α ε b := by
  unfold maskOf ByteArray.usize; rw [h]

theorem at'_one {b : ByteArray} (hs : Shape α ε b) (hf : b.size < USize.size) {j : USize} (hj : j.toNat < cap α ε b) :
    at' (cap α ε b) j.toNat 1 = ((j + 1) &&& maskOf α ε b).toNat := (next_toNat hs hf hj).symm

theorem Gap.next {a b : ByteArray} {x : α} {i j : Nat} (h : Gap ε a x b i j) : j < cap α ε a ∧ i ≠ j := by
  obtain ⟨m, h0, h1, h2, _⟩ := h.hole.scan
  exact ⟨h2 ▸ at'_lt (by omega) .., fun e => at'_ne h.hole.lt h0 h1 (h2.trans e.symm)⟩

/-- There is a free slot behind the hole. -/
theorem Gap.ends {a b : ByteArray} {x : α} {i j : Nat} (h : Gap ε a x b i j) :
    ∃ d, clr (slot α ε b) i (at' (cap α ε a) j d) = none ∧ at' (cap α ε a) j d ≠ i := by
  obtain ⟨k, hk, hne, e⟩ := h.hole.more
  obtain ⟨d, _, rfl⟩ := at'_surj hk j
  exact ⟨d, e, hne⟩

theorem least_keep {a b : ByteArray} {x : α} {i j j' : Nat} {h : Gap ε a x b i j} {k : Key α} (hj : clr (slot α ε b) i j = some k) (h' : Gap ε a x b i j')
    (e : j' = at' (cap α ε a) j 1) : least _ h'.ends < least _ h.ends := by
  subst e
  exact least_succ _ _ (by rw [at', Nat.add_zero, Nat.mod_eq_of_lt h.next.1]; rw [hj]; simp) fun d => by rw [at'_at', Nat.add_comm 1 d]

theorem least_move {a b c : ByteArray} {x : α} {i j j' : Nat} {h : Gap ε a x b i j} {k : Key α} (hj : clr (slot α ε b) i j = some k)
    (hs : clr (slot α ε c) j = shift (clr (slot α ε b) i) i j k) (h' : Gap ε a x c j j')
    (e : j' = at' (cap α ε a) j 1) : least _ h'.ends < least _ h.ends := by
  subst e
  refine least_succ _ _ (by rw [at', Nat.add_zero, Nat.mod_eq_of_lt h.next.1, hj]; simp) fun d => ?_
  rw [at'_at', Nat.add_comm 1 d, hs]
  generalize at' (cap α ε a) j (d + 1) = n
  have hij := h.next.2
  have h0 := h.hole.hole
  unfold shift
  generalize clr (slot α ε b) i = f at *
  unfold clr put
  by_cases h1 : n = j
  · simp [h1, hj]
  · by_cases h2 : n = i
    · simp [h2, hij]
    · simp [h1, h2]

theorem size_copyWordsU {b : ByteArray} {o p : USize} {hf h h'} : (copyWordsU α b o p hf h h').size = b.size :=
  (loop (α := α) (copyWord o p hf h h') ⟨b, rfl⟩).2

/-- `copySlot`, as compiled. -/
@[inline] def copySlotU (α ε : Type) [Flat α] [Load ε] (b : ByteArray) (hs : Shape α ε b) (hf : b.size < USize.size) (i j : USize) (hi : i.toNat < cap α ε b)
    (hj : j.toNat < cap α ε b) : ByteArray :=
  have hoi := offU_toNat hs hf hi
  have hoj := offU_toNat hs hf hj
  let c := copyWordsU α b (offU α ε i) (offU α ε j) hf (by rw [hoi]; exact hs.slot_le hi) (by rw [hoj]; exact hs.slot_le hj)
  have hz : c.size = b.size := size_copyWordsU
  have hli := loadOffU_toNat hs hf (Nat.le_of_lt hi)
  have hlj := loadOffU_toNat hs hf (Nat.le_of_lt hj)
  (Load.loop (ε := ε) (copyWord (loadOffU α ε i) (loadOffU α ε j) (by rw [hz]; exact hf) (by rw [hz, hli]; exact hs.load_le (Nat.le_of_lt hi))
    (by rw [hz, hlj]; exact hs.load_le (Nat.le_of_lt hj))) ⟨c, rfl⟩).1

theorem copySlotU_eq {b : ByteArray} {hs : Shape α ε b} {hf : b.size < USize.size} {i j : USize} {hi hj} (hij : i.toNat ≠ j.toNat) :
    copySlotU α ε b hs hf i j hi hj = copySlot α ε b i.toNat j.toNat := by
  have hoi := offU_toNat hs hf hi
  have hoj := offU_toNat hs hf hj
  have hli := loadOffU_toNat hs hf (Nat.le_of_lt hi)
  have hlj := loadOffU_toNat hs hf (Nat.le_of_lt hj)
  unfold copySlotU
  dsimp only
  rw [Load.loop_eq, fold_copyWord (by rw [hli, hlj]; exact loadOff_disj hij), copyWordsU_eq (by rw [hoi, hoj]; exact slotOff_disj hij), hoi, hoj, hli, hlj]
  rfl

/-- Go through the slots from `j` on, and close the hole in slot `i`. `a` is the table as it was: it is only here for the proofs. -/
@[specialize] def closeU (a : ByteArray) (x : α) (ha : WF α ε a) (hx : enc x ≠ zero α) (mask : USize)
    (b : ByteArray) (hf : b.size < USize.size) (hm : mask = maskOf α ε b) (i j : USize) (h : Gap ε a x b i.toNat j.toNat) : {c : ByteArray // Erased ε a x c} :=
  have hb : Shape α ε b := ha.toBody.toShape.congr h.size
  have hc : cap α ε b = cap α ε a := cap_congr h.size
  have hj : j.toNat < cap α ε b := by rw [hc]; exact h.next.1
  have hi : i.toNat < cap α ε b := by rw [hc]; exact h.hole.lt
  have hij := h.next.2
  have hoj := offU_toNat hb hf hj
  have hoi := offU_toNat hb hf hi
  have ho : 8 * ((offU α ε j).toNat + words α) ≤ b.size := by rw [hoj]; exact hb.slot_le hj
  have ho' : 8 * ((offU α ε i).toNat + words α) ≤ b.size := by rw [hoi]; exact hb.slot_le hi
  have hclr : clr (slot α ε b) i.toNat j.toNat = slot α ε b j.toNat := by simp [clr, hij.symm]
  if h0 : eqU α (fun _ _ => 0) b (offU α ε j) hf ho then
    let c := writeWordsU (fun _ _ => 0) b (offU α ε i) hf ho'
    have h1 : c = writeWords (fun _ (_ : _ < words α) => 0) b (slotOff α ε i.toNat) := by rw [← hoi]; exact writeWordsU_eq_words
    have hz : c.size = b.size := by rw [h1, size_writeWords]
    let n := getU c 0 (by rw [hz]; exact hf) (by have := hb.size; simp; omega)
    have hd := h.done (c := setU c 0 (n - 1) (by rw [hz]; exact hf) (by have := hb.size; simp; omega)) ha hx
      (by rw [hclr, slot_eq_none, ← hoj]; exact eqU_iff.mp h0)
      (by
        rw [setU_eq, h1, show n = W a 0 from ?_]; rfl
        rw [show n = _ from getU_eq, h1, W_writeWords (hb.slot_le hi), dite_eq_right (by have := two_le_slotOff (α := α) (ε := ε) (i := i.toNat); simp; omega)]; exact h.head 0 (by decide))
    ⟨setU c 0 (n - 1) (by rw [hz]; exact hf) (by have := hb.size; simp; omega), hd.2⟩
  else
    let home := hashWords α (wordU b (offU α ε j) hf ho)
    have hk : clr (slot α ε b) i.toNat j.toNat = some (keyAt α b (slotOff α ε j.toNat)) := by
      rw [hclr, slot_eq_some]; exact ⟨rfl, fun e => h0 (eqU_iff.mpr (by rw [hoj]; exact e))⟩
    have hh : home.toNat = hashKey (keyAt α b (slotOff α ε j.toNat)) := by
      rw [show home = _ from rfl, hashWords_eq]; congr 1; apply Vector.ext; intro n hn
      simp only [keyAt, Vector.getElem_ofFn]
      rw [wordU, getU_eq, add_toNat (n := b.size) (by omega) (by omega), hoj]
    have h1 := toward hb hf home hj
    have h2 := toward hb hf i hj
    have hn := at'_one hb hf hj
    have hn' : ((j + 1) &&& mask).toNat = at' (cap α ε a) j.toNat 1 := by rw [hm, ← hn, hc]
    if hd : ((j - home) &&& mask) < ((j - i) &&& mask) then
      have h' : Gap ε a x b i.toNat ((j + 1) &&& mask).toNat := by
        rw [hn']
        exact h.keep hk (hc ▸ h1.1) (by rw [← hh, ← hc]; exact h1.2) (hc ▸ h2.1) (by rw [← hc]; exact h2.2) (by rw [← hm]; exact USize.lt_iff_toNat_lt.mp hd)
      closeU a x ha hx mask b hf hm i ((j + 1) &&& mask) h'
    else
      let c := copySlotU α ε b hb hf i j hi hj
      have hcw : c = copySlot α ε b i.toNat j.toNat := copySlotU_eq hij
      have hz : c.size = b.size := by rw [hcw]; exact (copySlot_spec hb hi (hclr ▸ hk)).1
      have h' := h.move ha.toBody.toShape (hc ▸ hj) hk (hc ▸ h1.1) (by rw [← hh, ← hc]; exact h1.2) (hc ▸ h2.1) (by rw [← hc]; exact h2.2)
        (by rw [← hm]; exact Nat.le_of_not_lt (mt USize.lt_iff_toNat_lt.mpr hd)) hcw
      closeU a x ha hx mask c (by rw [hz]; exact hf) (by rw [hm, maskOf_congr hz]) j ((j + 1) &&& mask) (by rw [hn']; exact h'.2)
termination_by least _ h.ends
decreasing_by
  · exact least_keep (h := h) hk h' hn'
  · exact least_move (h := h) hk h'.1 (hn' ▸ h'.2) hn'

/-- `closeU`, for a table whose size does not fit a machine word. -/
@[specialize] def closeN (a : ByteArray) (x : α) (ha : WF α ε a) (hx : enc x ≠ zero α) (n : Nat) (hn : n = cap α ε a)
    (b : ByteArray) (i j : Nat) (h : Gap ε a x b i j) : {c : ByteArray // Erased ε a x c} :=
  have hij := h.next.2
  match hk : slot α ε b j with
  | none =>
    have hd := h.done ha hx (by simp [clr, hk]) rfl
    let left := W b 0 - 1
    have e : left = W a 0 - 1 := congrArg (· - 1) (h.head 0 (by decide))
    ⟨setW (writeWords (fun _ (_ : _ < words α) => 0) b (slotOff α ε i)) 0 left, by rw [e]; exact hd.2⟩
  | some k =>
    have hk' : clr (slot α ε b) i j = some k := by simp [clr, hij.symm, hk]
    have haway := away_spec h.next.1
    have hn' : at' n j 1 = at' (cap α ε a) j 1 := by rw [hn]
    if hd : away n (hashKey k) j < away n i j then
      have h' := h.keep hk' (haway _).1 (haway _).2 (haway _).1 (haway _).2 (hn ▸ hd)
      closeN a x ha hx n hn b i (at' n j 1) (hn' ▸ h')
    else
      have h' := h.move ha.toBody.toShape h.next.1 hk' (haway _).1 (haway _).2 (haway _).1 (haway _).2 (Nat.le_of_not_lt (hn ▸ hd)) rfl
      closeN a x ha hx n hn (copySlot α ε b i j) j (at' n j 1) (hn' ▸ h'.2)
termination_by least _ h.ends
decreasing_by
  · exact least_keep (h := h) hk' (hn' ▸ h') hn'
  · exact least_move (h := h) hk' h'.1 (hn' ▸ h'.2) hn'

@[noinline, specialize] def eraseSlow (b : ByteArray) (h : WF α ε b) (x : α) : {b' : ByteArray // Erased ε b x b'} :=
  if hm : Table.contains b h x then
    have hm := Table.contains_iff.mp hm
    if hx : enc x = zero α then ⟨setW b 1 0, erase_zero h hx hm⟩
    else closeN b x h hx _ rfl b (idx ε b x) (at' (cap α ε b) (idx ε b x) 1) (.start h (idx_lt h.toBody hx) ((slot_idx h.toBody hx).mp hm))
  else ⟨b, .same h (mt Table.contains_iff.mpr hm)⟩

/-- Take `x` out. -/
@[inline] def erase (b : ByteArray) (h : WF α ε b) (x : α) : {b' : ByteArray // Erased ε b x b'} :=
  if hf : Fits b then
    let ⟨(i, full), hi⟩ := locate b h hf.lt x
    if hm : full then
      have hm := hi.2.mp hm
      if hx : isZero x then
        ⟨setU b 1 0 hf.lt (by have := h.toBody.toShape.size; rw [toNat_one]; omega), by rw [setU_eq, toNat_one]; exact erase_zero h (isZero_iff.mp hx) hm⟩
      else
        have hx : enc x ≠ zero α := fun h => hx (isZero_iff.mpr h)
        have hc : i.toNat < cap α ε b := by rw [hi.1]; exact idx_lt h.toBody hx
        let mask := maskOf α ε b
        closeU b x h hx mask b hf.lt rfl i ((i + 1) &&& mask)
          (by rw [show ((i + 1) &&& mask).toNat = _ from (at'_one h.toBody.toShape hf.lt hc).symm]
              exact .start h hc (by rw [hi.1]; exact (slot_idx h.toBody hx).mp hm))
    else ⟨b, .same h (mt hi.2.mpr hm)⟩
  else
    let ⟨c, hc⟩ := eraseSlow b h (cold x)
    ⟨c, by rwa [cold_eq] at hc⟩

end Flat.Table

namespace FlatSet

open Table

variable {α : Type} [Flat α]

/-- Take `x` out. The other elements that were behind it in the table move up. -/
@[inline] def erase (s : FlatSet α) (x : α) : FlatSet α :=
  let ⟨b, h⟩ := s
  let r := Table.erase b h x
  ⟨r.1, r.2.wf⟩

theorem erased {s : FlatSet α} {x : α} : Erased Alone s.bytes x (s.erase x).bytes := (Table.erase s.bytes s.wf x).2

theorem mem_erase' {s : FlatSet α} {x y : α} : y ∈ s.erase x ↔ y ≠ x ∧ y ∈ s := erased.mem y

theorem nodup_toList {s : FlatSet α} : s.toList.Nodup := nodup_toArray
theorem length_toList {s : FlatSet α} : s.toList.length = s.size := size_toArray

section
variable [BEq α] [LawfulBEq α]
attribute [local instance] oneHash
set_theorems FlatSet α

@[simp, grind =] theorem mem_insertMany_flatArray {s : FlatSet α} {xs : FlatArray α} {y : α} : y ∈ s.insertMany xs ↔ y ∈ s ∨ y ∈ xs := by
  rw [FlatArray.mem_def, ← mem_insertMany_array]; simp only [insertMany, FlatArray.forIn_eq_forIn_toArray]

-- As for maps, see `map_theorems`.
set_option allowUnsafeReducibility true in
attribute [irreducible] emptyWithCapacity contains size containsThenInsert insert erase toArray fold
end

end FlatSet

namespace FlatMap

open Table

variable {κ ν : Type} [Flat κ] [Flat ν]

/-- Take the key `x` and its value out. -/
@[inline] def erase (m : FlatMap κ ν) (x : κ) : FlatMap κ ν :=
  let ⟨b, h⟩ := m
  let r := Table.erase b h x
  ⟨r.1, r.2.wf⟩

theorem erased {m : FlatMap κ ν} {x : κ} : Erased ν m.bytes x (m.erase x).bytes := (Table.erase m.bytes m.wf x).2

theorem mem_erase_iff {m : FlatMap κ ν} {x y : κ} : y ∈ m.erase x ↔ y ≠ x ∧ y ∈ m := erased.mem y

theorem look_erase_self {m : FlatMap κ ν} {x : κ} : (m.erase x).look x = none := ite_eq_right fun h => (mem_erase_iff.mp h).1 rfl

theorem look_erase {m : FlatMap κ ν} {x y : κ} (h : y ≠ x) : (m.erase x).look y = m.look y := by
  unfold look
  by_cases hy : y ∈ m
  · rw [ite_eq_left hy, ite_eq_left (mem_erase_iff.mpr ⟨h, hy⟩), value_congr (erased.load y h hy)]
  · rw [ite_eq_right hy, ite_eq_right (fun h' => hy (mem_erase_iff.mp h').2)]

/-- Change the value of `x` to `f` of it, where `none` is no entry. It looks for `x` twice, which `upsert` does not. -/
@[inline] def alter (m : FlatMap κ ν) (x : κ) (f : Option ν → Option ν) : FlatMap κ ν := match f m[x]? with | some v => m.insert x v | none => m.erase x

@[inline] def toList (m : FlatMap κ ν) : List (κ × ν) := m.toArray'.toList

theorem mem_toList_iff_look {m : FlatMap κ ν} {x : κ} {v : ν} : (x, v) ∈ m.toList ↔ m.look x = some v := by
  rw [← getElem?_eq_look]; exact Array.mem_toList_iff.trans mem_toArray'
theorem nodup_toList_keys {m : FlatMap κ ν} : (m.toList.map (·.1)).Nodup := by simpa [toList] using nodup_toArray_keys (m := m)
theorem length_toList {m : FlatMap κ ν} : m.toList.length = m.size := size_toArray'
theorem forIn_eq_forIn_toList {m : Type → Type} {β : Type} [Monad m] {t : FlatMap κ ν} {f : κ × ν → β → m (ForInStep β)} {b : β} :
    ForIn.forIn t b f = ForIn.forIn t.toList b f := by rw [forIn_eq_forIn_toArray', toList, Array.forIn_toList]
theorem fold_eq {β : Type} {f : β → κ → ν → β} {b : β} {m : FlatMap κ ν} : m.fold f b = m.toList.foldl (fun b p => f b p.1 p.2) b := by
  rw [fold_eq', toList, Array.foldl_toList]

abbrev Put (m : FlatMap κ ν) (k : κ) (x : Option ν) (m' : FlatMap κ ν) : Prop := Changed m.look m.size k x m'.look m'.size

section
variable {m m' : FlatMap κ ν} {k : κ} {v : ν}

theorem isSome_look : (m.look k).isSome.toNat = if k ∈ m then 1 else 0 := by unfold look; split <;> rfl

theorem Stored.put {f : Option ν → ν} (h : Stored m k f m') : Put m k (some (f m[k]?)) m' where
  self := by rw [getElem?_eq_look]; exact h.self
  other := h.other
  size := by
    rw [isSome_look, size, size, size_eq, size_eq]
    split
    · rw [h.num_old ‹_›]; rfl
    · rw [h.num_new ‹_›]; rfl

theorem put_erase : Put m k none (m.erase k) where
  self := look_erase_self
  other _ h := look_erase h
  size := by
    rw [isSome_look, size, size, size_eq, size_eq]
    split
    · exact erased.num_old ‹_›
    · exact erased.num_new ‹_›

theorem put_upsert {f : Option ν → ν} : Put m k (some (f m[k]?)) (m.upsert k f) := stored_upsert.put
theorem put_insert : Put m k (some v) (m.insert k v) := put_upsert (f := fun _ => v)
theorem put_insertIfNew : Put m k (some (m[k]?.getD v)) (m.insertIfNew k v) := put_upsert (f := (·.getD v))
theorem put_getThenInsertIfNew? : Put m k (some (m[k]?.getD v)) (m.getThenInsertIfNew? k v).2 := stored_getThenInsertIfNew?.put
theorem put_modify {f : ν → ν} : Put m k (m[k]?.map f) (m.modify k f) := by
  by_cases h : k ∈ m
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (isSome_getElem?.mpr h)
    rw [hv]; exact (modify_eq.1 v hv).put
  · rw [modify_eq.2 h, getElem?_eq_look, look, ite_eq_right h]
    exact ⟨ite_eq_right h, fun _ _ => rfl, by rw [look, ite_eq_right h]; rfl⟩
theorem put_alter {f : Option ν → Option ν} : Put m k (f m[k]?) (m.alter k f) := by
  unfold alter; split <;> rename_i h <;> rw [h]
  · exact put_insert
  · exact put_erase
end

map_operations FlatMap κ ν

section
variable [BEq κ] [LawfulBEq κ]
attribute [local instance] Flat.oneHash
map_theorems FlatMap κ ν
end

end FlatMap
