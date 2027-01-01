module

import all Init.Data.Nat.Power2.Basic
public import Flat.Array
public import Flat.Probe

@[expose] public section

/-! # A hash set that stores its elements directly

`FlatSet α` has the interface of `Std.HashSet α`. It is one block of memory: the number of stored elements, a word that says
whether the all-zero element is in, and then the slots. A slot of zeros is free. -/

open Flat Flat.Probe

namespace Flat.Table

/-- What stands in front of each key of a table: nothing in a set, and a value in a map. -/
class Load (ε : Type) where
  /-- how many words -/
  size : Nat
  /-- a loop over them, as in `Flat` -/
  loop {β : Type} : ((i : Nat) → i < size → β → β) → β → β
  loop_eq : ∀ {β : Type} (f : (i : Nat) → i < size → β → β) (b : β), loop f b = Nat.fold size f b

/-- The keys of a set stand alone. -/
inductive Alone

@[inline] instance : Load Alone := ⟨0, fun _ b => b, fun _ _ => (Nat.fold_zero ..).symm⟩
@[inline] instance {ν : Type} [Flat ν] : Load ν := ⟨words ν, loop, loop_eq⟩

variable {α ε : Type} [Flat α] [Load ε]

/-- The words of a value. -/
abbrev Key (α : Type) [Flat α] := Vector UInt64 (words α)

def enc (x : α) : Key α := Vector.ofFn fun i => word x i.1 i.2

theorem enc_inj {x y : α} (h : enc x = enc y) : x = y :=
  word_inj fun i hi => by simpa [enc] using congrArg (fun v => v[i]) h

/-- The words stored from word `o` on. -/
def keyAt (α : Type) [Flat α] (b : ByteArray) (o : Nat) : Key α := Vector.ofFn fun i => W b (o + i.1)

def zero (α : Type) [Flat α] : Key α := Vector.ofFn fun _ => 0

/-- Mix the words into one. No proof looks inside. -/
@[inline, irreducible] def mix (h w : UInt64) : UInt64 :=
  let h := (h ^^^ w) * 0x9E3779B97F4A7C15
  h ^^^ (h >>> 32)

@[inline] def mixWord {n : Nat} (g : (i : Nat) → i < n → UInt64) (i : Nat) (h : i < n) (acc : UInt64) : UInt64 := mix acc (g i h)

/-- The words in one, mixed once more. With a single `mix`, records that differ only in the last field of a word
share their low bits, and all of them start their search at the same slot. -/
@[inline] def hashWords64 (α : Type) [Flat α] (g : (i : Nat) → i < words α → UInt64) : UInt64 :=
  mix (loop (α := α) (mixWord g) 0) 0

@[inline] def hashWords (α : Type) [Flat α] (g : (i : Nat) → i < words α → UInt64) : USize := (hashWords64 α g).toUSize

def hashKey (k : Key α) : Nat := (hashWords α fun i h => k[i]).toNat

/-- How many words it is from one slot to the next. -/
def stride (α ε : Type) [Flat α] [Load ε] : Nat := words α + Load.size ε

theorem stride_eq : stride α ε = words α + Load.size ε := rfl

/-- The number of slots. -/
def cap (α ε : Type) [Flat α] [Load ε] (b : ByteArray) : Nat := (b.size / 8 - (2 + Load.size ε)) / stride α ε

/-- Where the load of slot `i` starts. The key follows it. Slot `cap` has a load and no key: it is for the key that is all zero. -/
def loadOff (α ε : Type) [Flat α] [Load ε] (i : Nat) : Nat := 2 + i * stride α ε

/-- Where the key of slot `i` starts. -/
def slotOff (α ε : Type) [Flat α] [Load ε] (i : Nat) : Nat := loadOff α ε i + Load.size ε

def slot (α ε : Type) [Flat α] [Load ε] (b : ByteArray) (i : Nat) : Option (Key α) :=
  if keyAt α b (slotOff α ε i) = zero α then none else some (keyAt α b (slotOff α ε i))

/-- The load of slot `i`. -/
def loadAt (α ε : Type) [Flat α] [Load ε] (b : ByteArray) (i : Nat) : Vector UInt64 (Load.size ε) := Vector.ofFn fun n => W b (loadOff α ε i + n.1)

/-- The shape of a table: two words, a power of two of slots, and one more load. -/
structure Shape (α ε : Type) [Flat α] [Load ε] (b : ByteArray) : Prop where
  size : b.size = 8 * (2 + Load.size ε + cap α ε b * stride α ε)
  pow : ∃ k, cap α ε b = 2 ^ k

/-- The slots are a hash table of valid elements with room left. -/
structure Body (α ε : Type) [Flat α] [Load ε] (b : ByteArray) : Prop extends Shape α ε b where
  good : Good hashKey (cap α ε b) (slot α ε b)
  free : used (slot α ε b) (cap α ε b) < cap α ε b
  valid : ∀ k, Has (cap α ε b) (slot α ε b) k → ∃ x : α, enc x = k

structure WF (α ε : Type) [Flat α] [Load ε] (b : ByteArray) : Prop extends Body α ε b where
  count : W b 0 = UInt64.ofNat (used (slot α ε b) (cap α ε b))
  flag : W b 1 ≠ 0 → ∃ x : α, enc x = zero α

theorem Shape.cap_pos {b : ByteArray} (h : Shape α ε b) : 0 < cap α ε b := by
  obtain ⟨k, hk⟩ := h.pow; rw [hk]; exact Nat.two_pow_pos k

theorem Shape.slot_le {b : ByteArray} (h : Shape α ε b) {i : Nat} (hi : i < cap α ε b) :
    8 * (slotOff α ε i + words α) ≤ b.size := by
  have := Nat.mul_le_mul_right (stride α ε) (show i + 1 ≤ cap α ε b from hi)
  have := stride_eq (α := α) (ε := ε)
  rw [Nat.succ_mul] at *
  rw [h.size, slotOff, loadOff]; omega

theorem Shape.load_le {b : ByteArray} (h : Shape α ε b) {i : Nat} (hi : i ≤ cap α ε b) :
    8 * (loadOff α ε i + Load.size ε) ≤ b.size := by
  have := Nat.mul_le_mul_right (stride α ε) hi
  rw [h.size, loadOff]; omega

theorem cap_congr {b c : ByteArray} (h : c.size = b.size) : cap α ε c = cap α ε b := by simp [cap, h]

theorem Shape.congr {b c : ByteArray} (h : Shape α ε b) (e : c.size = b.size) : Shape α ε c :=
  ⟨by rw [cap_congr e, e, h.size], by rw [cap_congr e]; exact h.pow⟩

/-! ## Machine-word arithmetic -/

theorem toNat_one : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)
theorem toNat_two : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)
theorem toNat_three : (3 : USize).toNat = 3 := USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)

theorem Shape.lt {b : ByteArray} (h : Shape α ε b) (hf : b.size < USize.size) :
    8 * (2 + Load.size ε + cap α ε b * stride α ε) < USize.size ∧ cap α ε b < USize.size ∧ stride α ε < USize.size := by
  have h1 := h.size ▸ hf
  have := Nat.le_mul_of_pos_right (cap α ε b) (show 0 < stride α ε from Nat.add_pos_left words_pos _)
  have := Nat.le_mul_of_pos_left (stride α ε) h.cap_pos
  exact ⟨h1, by omega, by omega⟩

/-- `cap - 1`, computed from the size of the block. -/
@[inline] def maskOf (α ε : Type) [Flat α] [Load ε] (b : @& ByteArray) : USize :=
  ((b.usize >>> 3) - USize.ofNat (2 + Load.size ε)) / USize.ofNat (stride α ε) - 1

theorem maskOf_toNat {b : ByteArray} (h : Shape α ε b) (hf : b.size < USize.size) : (maskOf α ε b).toNat = cap α ε b - 1 := by
  obtain ⟨h1, h2, h3⟩ := h.lt hf
  have h32 := System.Platform.le_numBits
  have hp := h.cap_pos
  have e1 : (b.usize >>> 3).toNat = b.size / 8 := by
    rw [USize.toNat_shiftRight, toNat_three, Nat.mod_eq_of_lt (by omega : 3 < System.Platform.numBits), ByteArray.usize,
      USize.toNat_ofNat_of_lt' hf, Nat.shiftRight_eq_div_pow]
  have h8 : b.size / 8 = 2 + Load.size ε + cap α ε b * stride α ε := by rw [h.size]; omega
  have e0 : (USize.ofNat (2 + Load.size ε)).toNat = 2 + Load.size ε := USize.toNat_ofNat_of_lt' (by omega)
  have e2 : (b.usize >>> 3 - USize.ofNat (2 + Load.size ε)).toNat = b.size / 8 - (2 + Load.size ε) := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [e1, e0]; omega)), e1, e0]
  have e3 : ((b.usize >>> 3 - USize.ofNat (2 + Load.size ε)) / USize.ofNat (stride α ε)).toNat = cap α ε b := by
    rw [USize.toNat_div, e2, USize.toNat_ofNat_of_lt' h3]; rfl
  rw [maskOf, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [e3, toNat_one]; omega)), e3, toNat_one]

theorem and_mask {b : ByteArray} (h : Shape α ε b) (hf : b.size < USize.size) (x : USize) :
    (x &&& maskOf α ε b).toNat = x.toNat % cap α ε b := by
  obtain ⟨k, hk⟩ := h.pow
  rw [USize.toNat_and, maskOf_toNat h hf, hk, Nat.and_two_pow_sub_one_eq_mod]

@[inline] def offU (α ε : Type) [Flat α] [Load ε] (i : USize) : USize := USize.ofNat (2 + Load.size ε) + i * USize.ofNat (stride α ε)
@[inline] def loadOffU (α ε : Type) [Flat α] [Load ε] (i : USize) : USize := 2 + i * USize.ofNat (stride α ε)

theorem mul_toNat {b : ByteArray} (h : Shape α ε b) (hf : b.size < USize.size) {i : USize} (hi : i.toNat ≤ cap α ε b) :
    (i * USize.ofNat (stride α ε)).toNat = i.toNat * stride α ε ∧ 2 + Load.size ε + i.toNat * stride α ε < USize.size := by
  obtain ⟨h1, _, h3⟩ := h.lt hf
  have := Nat.mul_le_mul_right (stride α ε) hi
  rw [USize.toNat_mul, USize.toNat_ofNat_of_lt' h3]
  exact ⟨Nat.mod_eq_of_lt (show _ < USize.size by omega), by omega⟩

theorem offU_toNat {b : ByteArray} (h : Shape α ε b) (hf : b.size < USize.size) {i : USize} (hi : i.toNat < cap α ε b) :
    (offU α ε i).toNat = slotOff α ε i.toNat := by
  obtain ⟨e, h1⟩ := mul_toNat h hf (Nat.le_of_lt hi)
  rw [offU, USize.toNat_add, USize.toNat_ofNat_of_lt' (by omega), e, slotOff, loadOff, Nat.add_right_comm]
  exact Nat.mod_eq_of_lt (show _ < USize.size by omega)

theorem loadOffU_toNat {b : ByteArray} (h : Shape α ε b) (hf : b.size < USize.size) {i : USize} (hi : i.toNat ≤ cap α ε b) :
    (loadOffU α ε i).toNat = loadOff α ε i.toNat := by
  obtain ⟨e, h1⟩ := mul_toNat h hf hi
  rw [loadOffU, USize.toNat_add, toNat_two, e, loadOff]
  exact Nat.mod_eq_of_lt (show _ < USize.size by omega)

/-! ## Comparing a slot -/

@[inline] def sameWord {n : Nat} (g : (i : Nat) → i < n → UInt64) (b : @& ByteArray) (o : USize) (hf : b.size < USize.size)
    (h : 8 * (o.toNat + n) ≤ b.size) (i : Nat) (hi : i < n) (acc : Bool) : Bool := acc && wordU b o hf h i hi == g i hi

/-- The words from `o` on are the given ones. -/
@[inline] def eqU (α : Type) [Flat α] (g : (i : Nat) → i < words α → UInt64) (b : @& ByteArray) (o : USize)
    (hf : b.size < USize.size) (h : 8 * (o.toNat + words α) ≤ b.size) : Bool :=
  loop (α := α) (sameWord g b o hf h) true

theorem eqU_iff {g : (i : Nat) → i < words α → UInt64} {b : ByteArray} {o : USize} {hf h} :
    eqU α g b o hf h = true ↔ keyAt α b o.toNat = Vector.ofFn fun i => g i.1 i.2 := by
  unfold eqU sameWord wordU
  rw [loop_eq, fold_and]
  simp only [true_and, beq_iff_eq, getU_eq]
  constructor
  · intro h1
    apply Vector.ext; intro i hi
    have := h1 i hi
    rw [add_toNat (n := b.size) (by omega) (by omega)] at this
    simpa [keyAt] using this
  · intro h1 i hi
    rw [add_toNat (n := b.size) (by omega) (by omega)]
    simpa [keyAt] using congrArg (fun v => v[i]) h1

theorem slot_eq_none {b : ByteArray} {i : Nat} : slot α ε b i = none ↔ keyAt α b (slotOff α ε i) = zero α := by
  unfold slot; split <;> simp_all

theorem slot_eq_some {b : ByteArray} {i : Nat} {k : Key α} :
    slot α ε b i = some k ↔ keyAt α b (slotOff α ε i) = k ∧ k ≠ zero α := by
  unfold slot; split
  · rename_i h; simp only [reduceCtorEq, false_iff]; rintro ⟨rfl, h'⟩; exact h' h
  · rename_i h; simp only [Option.some.injEq]; constructor
    · rintro rfl; exact ⟨rfl, h⟩
    · exact fun h => h.1

theorem hashWords_eq {g : (i : Nat) → i < words α → UInt64} :
    (hashWords α g).toNat = hashKey (α := α) (Vector.ofFn fun i => g i.1 i.2) := by
  unfold hashKey
  rw [show (fun i h => (Vector.ofFn fun i => g i.1 i.2 : Key α)[i]) = g by funext i h; simp]

/-! ## Probing -/

theorem isZero_iff {x : α} : isZero x = true ↔ enc x = zero α := by
  rw [isZero_iff_word]
  constructor
  · intro h; apply Vector.ext; intro i hi; simpa [enc, zero] using h i hi
  · intro h i hi; simpa [enc, zero] using congrArg (fun v => v[i]) h

/-- Probing for `k` has come to slot `i` and has not met it or a free slot before. -/
def At (ε : Type) [Load ε] (b : ByteArray) (k : Key α) (i : Nat) : Prop :=
  ∃ d, at' (cap α ε b) (hashKey k) d = i ∧ ∀ e < d, slot α ε b (at' (cap α ε b) (hashKey k) e) ≠ none ∧
    slot α ε b (at' (cap α ε b) (hashKey k) e) ≠ some k

/-- Probing for `k` stops at slot `i`. -/
def StopsAt (ε : Type) [Load ε] (b : ByteArray) (k : Key α) (i : Nat) : Prop :=
  ∃ d, at' (cap α ε b) (hashKey k) d = i ∧ Stops (cap α ε b) (slot α ε b) (hashKey k) k d

theorem least_at {b : ByteArray} (hfree : ∃ j < cap α ε b, slot α ε b j = none) (i : Nat) :
    ∃ d, slot α ε b (at' (cap α ε b) i d) = none := by
  obtain ⟨j, hj, e⟩ := hfree
  obtain ⟨d, _, rfl⟩ := at'_surj hj i
  exact ⟨d, e⟩

theorem next_toNat {b : ByteArray} (hs : Shape α ε b) (hf : b.size < USize.size) {i : USize} (hi : i.toNat < cap α ε b) :
    ((i + 1) &&& maskOf α ε b).toNat = (i.toNat + 1) % cap α ε b := by
  rw [and_mask hs hf, USize.toNat_add, toNat_one, Nat.mod_eq_of_lt (a := i.toNat + 1)]
  exact show _ < USize.size by have := (hs.lt hf).2.1; omega

/-- Find the slot where probing stops: the one that holds the words `g`, or the free one where they go. -/
@[specialize] def findU (α ε : Type) [Flat α] [Load ε] (g : (i : Nat) → i < words α → UInt64) (b : @& ByteArray) (mask : USize)
    (hs : Shape α ε b) (hf : b.size < USize.size) (hm : mask = maskOf α ε b) (hfree : ∃ j < cap α ε b, slot α ε b j = none)
    (hz : (Vector.ofFn fun i => g i.1 i.2) ≠ zero α)
    (i : USize) (hi : i.toNat < cap α ε b) (ha : At ε b (Vector.ofFn fun i => g i.1 i.2) i.toNat) :
    {i : USize // i.toNat < cap α ε b ∧ StopsAt ε (α := α) b (Vector.ofFn fun i => g i.1 i.2) i.toNat} :=
  have ho : 8 * ((offU α ε i).toNat + words α) ≤ b.size := by rw [offU_toNat hs hf hi]; exact hs.slot_le hi
  if h : eqU α (fun _ _ => 0) b (offU α ε i) hf ho || eqU α g b (offU α ε i) hf ho then
    ⟨i, hi, by
      obtain ⟨d, h1, h2⟩ := ha
      refine ⟨d, h1, ?_, h2⟩
      rw [h1, slot_eq_none, slot_eq_some, ← offU_toNat hs hf hi]
      rw [Bool.or_eq_true, eqU_iff, eqU_iff] at h
      exact h.imp id fun h => ⟨h, hz⟩⟩
  else
    findU α ε g b mask hs hf hm hfree hz ((i + 1) &&& mask)
      (by rw [hm, and_mask hs hf]; exact Nat.mod_lt _ hs.cap_pos)
      (by
        obtain ⟨d, h1, h2⟩ := ha
        refine ⟨d + 1, by rw [at'_succ, h1, hm, next_toNat hs hf hi], fun e he => ?_⟩
        by_cases hed : e = d
        · subst hed
          rw [h1, Ne, Ne, slot_eq_none, slot_eq_some, ← offU_toNat hs hf hi]
          rw [Bool.or_eq_true, eqU_iff, eqU_iff, not_or] at h
          exact ⟨h.1, fun h' => h.2 h'.1⟩
        · exact h2 e (by omega))
termination_by least _ (least_at hfree i.toNat)
decreasing_by
  apply least_succ
  · rw [Bool.or_eq_true, eqU_iff, not_or, offU_toNat hs hf hi] at h
    rw [at', Nat.add_zero, Nat.mod_eq_of_lt hi, slot_eq_none]
    exact h.1
  · intro d
    rw [hm, next_toNat hs hf hi]
    simp only [at', Nat.mod_add_mod]
    rw [show i.toNat + 1 + d = i.toNat + (d + 1) by omega]

/-! ## Storing an element -/

theorem keyAt_eq_enc {b : ByteArray} {o : Nat} {x : α} (h : ∀ i hi, W b (o + i) = word x i hi) : keyAt α b o = enc x := by
  apply Vector.ext; intro i hi; simpa [keyAt, enc] using h i hi

theorem keyAt_congr {b c : ByteArray} {o p : Nat} (h : ∀ i < words α, W b (o + i) = W c (p + i)) :
    keyAt α b o = keyAt α c p := by
  apply Vector.ext; intro i hi; simpa [keyAt] using h i hi

theorem slot_congr {b c : ByteArray} {i : Nat} (h : ∀ j, slotOff α ε i ≤ j → j < slotOff α ε i + words α → W c j = W b j) :
    slot α ε c i = slot α ε b i := by
  unfold slot
  rw [keyAt_congr (b := c) (c := b) (p := slotOff α ε i) fun j hj => h _ (by omega) (by omega)]

theorem slotOff_disj {i j : Nat} (h : i ≠ j) :
    slotOff α ε i + words α ≤ slotOff α ε j ∨ slotOff α ε j + words α ≤ slotOff α ε i := by
  unfold slotOff loadOff
  have := stride_eq (α := α) (ε := ε)
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := Nat.mul_le_mul_right (stride α ε) (show i + 1 ≤ j from h)
    rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right (stride α ε) (show j + 1 ≤ i from h)
    rw [Nat.succ_mul] at this; omega

theorem loadOff_disj {i j : Nat} (h : i ≠ j) :
    loadOff α ε i + Load.size ε ≤ loadOff α ε j ∨ loadOff α ε j + Load.size ε ≤ loadOff α ε i := by
  unfold loadOff
  have := stride_eq (α := α) (ε := ε)
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := Nat.mul_le_mul_right (stride α ε) (show i + 1 ≤ j from h)
    rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right (stride α ε) (show j + 1 ≤ i from h)
    rw [Nat.succ_mul] at this; omega

theorem load_slot_disj {i j : Nat} : loadOff α ε i + Load.size ε ≤ slotOff α ε j ∨ slotOff α ε j + words α ≤ loadOff α ε i := by
  unfold slotOff loadOff
  have := stride_eq (α := α) (ε := ε)
  rcases Nat.lt_or_ge j i with h | h
  · have := Nat.mul_le_mul_right (stride α ε) (show j + 1 ≤ i from h)
    rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right (stride α ε) h; omega

theorem two_le_loadOff {i : Nat} : 2 ≤ loadOff α ε i := Nat.le_add_right ..
theorem two_le_slotOff {i : Nat} : 2 ≤ slotOff α ε i := Nat.le_trans two_le_loadOff (Nat.le_add_right ..)

theorem slot_writeAt {b : ByteArray} (hs : Shape α ε b) {i : Nat} (hi : i < cap α ε b) {x : α} (hx : enc x ≠ zero α) (j : Nat) :
    slot α ε (writeAt x b (slotOff α ε i)) j = put (slot α ε b) i (enc x) j := by
  have hw := W_writeAt (x := x) (hs.slot_le hi)
  unfold put
  split
  · rename_i e; subst e
    rw [slot_eq_some]
    exact ⟨keyAt_eq_enc fun k hk => by
      rw [hw, dite_eq_left (by omega)]; congr 1; omega, hx⟩
  · rename_i e
    have := slotOff_disj (α := α) (ε := ε) e
    exact slot_congr fun k h1 h2 => by rw [hw, dite_eq_right (by omega)]

theorem slot_setW {b : ByteArray} (hs : Shape α ε b) {i : Nat} (hi : i < 2) (w : UInt64) (j : Nat) :
    slot α ε (setW b i w) j = slot α ε b j :=
  slot_congr fun k h1 h2 => by
    rw [W_setW _ (by rw [hs.size]; omega), ite_eq_right (by have := two_le_slotOff (α := α) (ε := ε) (i := j); omega)]

theorem Body.congr {b c : ByteArray} (hb : Body α ε b) (hz : c.size = b.size) (h : ∀ j, slot α ε c j = slot α ε b j) : Body α ε c := by
  have hc := cap_congr (α := α) (ε := ε) hz
  have hf : slot α ε c = slot α ε b := funext h
  refine ⟨hb.toShape.congr hz, ?_, ?_, ?_⟩ <;> rw [hc, hf]
  · exact hb.good
  · exact hb.free
  · exact hb.valid

theorem Body.pos {b : ByteArray} (hb : Body α ε b) : 0 < cap α ε b := hb.toShape.cap_pos

theorem Body.exists_free {b : ByteArray} (hb : Body α ε b) : ∃ j < cap α ε b, slot α ε b j = none := Probe.exists_free hb.free

/-- What storing a new element does. -/
structure Placed (α ε : Type) [Flat α] [Load ε] (b : ByteArray) (x : α) (b' : ByteArray) : Prop where
  body : Body α ε b'
  size : b'.size = b.size
  used : used (slot α ε b') (cap α ε b') = used (slot α ε b) (cap α ε b) + 1
  has : ∀ k, Has (cap α ε b') (slot α ε b') k ↔ k = enc x ∨ Has (cap α ε b) (slot α ε b) k
  head : ∀ i < 2, W b' i = W b i

theorem place {b : ByteArray} (hb : Body α ε b) {x : α} (hx : enc x ≠ zero α) {i : Nat} (hi : i < cap α ε b)
    (hs : StopsAt ε b (enc x) i) (hn : slot α ε b i = none) (room : Probe.used (slot α ε b) (cap α ε b) + 1 < cap α ε b) :
    Placed α ε b x (writeAt x b (slotOff α ε i)) := by
  have hz : (writeAt x b (slotOff α ε i)).size = b.size := size_writeAt
  have hc := cap_congr (α := α) (ε := ε) hz
  have hf : slot α ε (writeAt x b (slotOff α ε i)) = put (slot α ε b) i (enc x) := funext (slot_writeAt hb.toShape hi hx)
  have hu : used (slot α ε (writeAt x b (slotOff α ε i))) (cap α ε (writeAt x b (slotOff α ε i))) = used (slot α ε b) (cap α ε b) + 1 := by
    rw [hc, hf, used_put hn, ite_eq_left hi]
  have hh : ∀ k, Has (cap α ε (writeAt x b (slotOff α ε i))) (slot α ε (writeAt x b (slotOff α ε i))) k ↔
      k = enc x ∨ Has (cap α ε b) (slot α ε b) k := fun k => by rw [hc, hf, has_put hi (.inl hn)]
  refine ⟨⟨hb.toShape.congr hz, ?_, ?_, ?_⟩, hz, hu, hh, fun j hj => ?_⟩
  · obtain ⟨d, rfl, hd⟩ := hs
    rw [hc, hf]; exact hb.good.put hd
  · rw [hu, hc]; exact room
  · intro k hk
    rcases (hh k).mp hk with rfl | h
    · exact ⟨x, rfl⟩
    · exact hb.valid k h
  · rw [W_writeAt (hb.toShape.slot_le hi), dite_eq_right (by have := two_le_slotOff (α := α) (ε := ε) (i := i); omega)]

/-! ## Loads -/

theorem loadAt_congr {b c : ByteArray} {i j : Nat} (h : ∀ n < Load.size ε, W c (loadOff α ε j + n) = W b (loadOff α ε i + n)) :
    loadAt α ε c j = loadAt α ε b i := by
  apply Vector.ext; intro n hn; simpa [loadAt] using h n hn

theorem loadAt_eq {b c : ByteArray} {i j : Nat} (h : loadAt α ε c j = loadAt α ε b i) {n : Nat} (hn : n < Load.size ε) :
    W c (loadOff α ε j + n) = W b (loadOff α ε i + n) := by
  simpa [loadAt] using congrArg (fun v => v[n]) h

theorem loadAt_writeAt {b : ByteArray} (hs : Shape α ε b) {i : Nat} (hi : i < cap α ε b) {x : α} (j : Nat) :
    loadAt α ε (writeAt x b (slotOff α ε i)) j = loadAt α ε b j :=
  loadAt_congr fun n hn => by
    have := load_slot_disj (α := α) (ε := ε) (i := j) (j := i)
    rw [W_writeAt (hs.slot_le hi), dite_eq_right (by omega)]

theorem loadAt_setW {b : ByteArray} (hs : Shape α ε b) {i : Nat} (hi : i < 2) (w : UInt64) (j : Nat) : loadAt α ε (setW b i w) j = loadAt α ε b j :=
  loadAt_congr fun n hn => by
    have := two_le_loadOff (α := α) (ε := ε) (i := j)
    rw [W_setW _ (by rw [hs.size]; omega), ite_eq_right (by omega)]

/-- Store the load `g` in front of slot `i`. -/
def putLoad (α ε : Type) [Flat α] [Load ε] (g : (n : Nat) → n < Load.size ε → UInt64) (b : ByteArray) (i : Nat) : ByteArray := writeWords g b (loadOff α ε i)

@[simp] theorem size_putLoad {g : (n : Nat) → n < Load.size ε → UInt64} {b : ByteArray} {i : Nat} : (putLoad α ε g b i).size = b.size := size_writeWords

/-- Changing the load of a slot changes neither the first two words, nor the keys, nor other loads. -/
theorem putLoad_spec {b : ByteArray} (hs : Shape α ε b) {g : (n : Nat) → n < Load.size ε → UInt64} {i : Nat} (hi : i ≤ cap α ε b) :
    (∀ n < 2, W (putLoad α ε g b i) n = W b n) ∧ (∀ j, slot α ε (putLoad α ε g b i) j = slot α ε b j) ∧
      ∀ j, loadAt α ε (putLoad α ε g b i) j = if j = i then Vector.ofFn fun n => g n.1 n.2 else loadAt α ε b j := by
  have hw := W_writeWords (g := g) (hs.load_le hi)
  refine ⟨fun n hn => ?_, fun j => slot_congr fun k h1 h2 => ?_, fun j => ?_⟩
  · have := two_le_loadOff (α := α) (ε := ε) (i := i)
    rw [putLoad, hw, dite_eq_right (by omega)]
  · have := load_slot_disj (α := α) (ε := ε) (i := i) (j := j)
    rw [putLoad, hw, dite_eq_right (by omega)]
  · split
    · rename_i e; subst e
      apply Vector.ext; intro n hn
      simp only [loadAt, Vector.getElem_ofFn]
      rw [putLoad, hw, dite_eq_left (by omega)]; congr 1; omega
    · rename_i e
      have := loadOff_disj (α := α) (ε := ε) e
      exact loadAt_congr fun n hn => by rw [putLoad, hw, dite_eq_right (by omega)]

/-- `putLoad` of the load of slot `i` of `a`, as compiled. The places are offsets of words. -/
@[inline] def copyLoadU (ε : Type) [Load ε] (a : @& ByteArray) (b : ByteArray) (p o : USize) (ha : a.size < USize.size) (hb : b.size < USize.size)
    (hp : 8 * (p.toNat + Load.size ε) ≤ a.size) (ho : 8 * (o.toNat + Load.size ε) ≤ b.size) : ByteArray :=
  (Load.loop (ε := ε) (putWord (wordU a p ha hp) o hb ho) ⟨b, rfl⟩).1

theorem copyLoadU_eq {a b : ByteArray} {i j : Nat} {p o : USize} {ha hb hp ho} (ep : p.toNat = loadOff α ε i) (eo : o.toNat = loadOff α ε j) :
    copyLoadU ε a b p o ha hb hp ho = putLoad α ε (fun n _ => W a (loadOff α ε i + n)) b j := by
  unfold copyLoadU
  rw [Load.loop_eq, fold_putWord, eo, putLoad]
  congr 1; funext n hn
  rw [wordU, getU_eq, add_toNat (n := a.size) (by omega) (by omega), ep]

/-! ## The slot of a key -/

/-- The slot of `x`, or the one where it would go. -/
def idx (ε : Type) [Load ε] (b : ByteArray) (x : α) : Nat :=
  if enc x = zero α then cap α ε b else at' (cap α ε b) (hashKey (enc x)) (find (cap α ε b) (slot α ε b) (hashKey (enc x)) (enc x))

theorem idx_zero {b : ByteArray} {x : α} (hx : enc x = zero α) : idx ε b x = cap α ε b := ite_eq_left hx

theorem idx_congr {b c : ByteArray} (hz : c.size = b.size) (h : ∀ j, slot α ε c j = slot α ε b j) (x : α) : idx ε c x = idx ε b x := by
  unfold idx; rw [cap_congr hz, show slot α ε c = slot α ε b from funext h]

theorem stops_unique {β : Type} {n s d e : Nat} {f : Nat → Option β} {a : β} (h : Stops n f s a d) (h' : Stops n f s a e) : d = e := by
  rcases Nat.lt_trichotomy d e with lt | rfl | lt
  · have := h'.before d lt; rcases h.here with h | h <;> simp_all
  · rfl
  · have := h.before e lt; rcases h'.here with h | h <;> simp_all

theorem StopsAt.eq_idx {b : ByteArray} (hb : Body α ε b) {x : α} (hx : enc x ≠ zero α) {i : Nat} (h : StopsAt ε b (enc x) i) : i = idx ε b x := by
  obtain ⟨d, rfl, hd⟩ := h
  rw [idx, ite_eq_right hx, stops_unique hd (find_stops hb.exists_free _ _)]

theorem idx_le {b : ByteArray} (hb : Body α ε b) {x : α} : idx ε b x ≤ cap α ε b := by
  unfold idx; split
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (at'_lt hb.pos ..)

theorem idx_lt {b : ByteArray} (hb : Body α ε b) {x : α} (hx : enc x ≠ zero α) : idx ε b x < cap α ε b := by
  rw [idx, ite_eq_right hx]; exact at'_lt hb.pos ..

theorem has_idx {b : ByteArray} (hb : Body α ε b) {x : α} (hx : enc x ≠ zero α) :
    Has (cap α ε b) (slot α ε b) (enc x) ↔ slot α ε b (idx ε b x) = some (enc x) := by
  rw [idx, ite_eq_right hx, hb.good.has_iff hb.pos (find_stops hb.exists_free _ _)]

theorem idx_eq {b : ByteArray} (hb : Body α ε b) {x : α} {i : Nat} (hi : i < cap α ε b) (e : slot α ε b i = some (enc x)) : idx ε b x = i := by
  have hx := (slot_eq_some.mp e).2
  exact hb.good.inj (idx_lt hb hx) hi ((has_idx hb hx).mp ⟨i, hi, e⟩) e

/-- A key stays where it is when a free slot is filled. -/
theorem idx_put {b c : ByteArray} (hb : Body α ε b) (hc : Body α ε c) (hz : c.size = b.size) {i : Nat} {x y : α}
    (hslot : ∀ j, slot α ε c j = put (slot α ε b) i (enc x) j) (hfree : slot α ε b i = none) (hy : enc y ≠ zero α) (h : Has (cap α ε b) (slot α ε b) (enc y)) :
    idx ε c y = idx ε b y ∧ idx ε b y ≠ i := by
  have := (has_idx hb hy).mp h
  have hne : idx ε b y ≠ i := fun e => by rw [e, hfree] at this; simp at this
  exact ⟨idx_eq hc (by rw [cap_congr hz]; exact idx_lt hb hy) (by rw [hslot, put, ite_eq_right hne, this]), hne⟩

/-! ## Growing -/

/-- The first `i` slots of `old` have been put into `new`, which has room for all. -/
structure Moved (α ε : Type) [Flat α] [Load ε] (old new : ByteArray) (i : Nat) : Prop where
  le : i ≤ cap α ε old
  body : Body α ε new
  twice : cap α ε new = 2 * cap α ε old
  used : used (slot α ε new) (cap α ε new) = used (slot α ε old) i
  has : ∀ k, Has (cap α ε new) (slot α ε new) k ↔ ∃ j < i, slot α ε old j = some k
  load : ∀ j < i, ∀ x : α, slot α ε old j = some (enc x) → loadAt α ε new (idx ε new x) = loadAt α ε old j

theorem Moved.skip {old new : ByteArray} {i : Nat} (h : Moved α ε old new i) (hi : i < cap α ε old)
    (hn : slot α ε old i = none) : Moved α ε old new (i + 1) := by
  refine ⟨hi, h.body, h.twice, by simp [h.used, Probe.used, hn], fun k => ?_,
    fun j hj x e => if hji : j = i then by subst hji; rw [hn] at e; simp at e else h.load j (by omega) x e⟩
  rw [h.has]
  constructor
  · rintro ⟨j, hj, e⟩; exact ⟨j, by omega, e⟩
  · rintro ⟨j, hj, e⟩
    by_cases hij : j = i
    · subst hij; simp [hn] at e
    · exact ⟨j, by omega, e⟩

/-- An element read back from an occupied slot is the one that was stored. -/
theorem Body.enc_readAt {b : ByteArray} (hb : Body α ε b) {i : Nat} (hi : i < cap α ε b) (hn : slot α ε b i ≠ none) :
    slot α ε b i = some (enc (readAt α b (slotOff α ε i))) := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨x, rfl⟩ := hb.valid k ⟨i, hi, hk⟩
  have h1 := (slot_eq_some.mp hk).1
  have : readAt α b (slotOff α ε i) = x := by
    refine Eq.trans (congrArg ofWords ?_) (ofWords_word x)
    funext j hj; simpa [keyAt, enc] using congrArg (fun v => v[j]) h1
  rw [this, hk]

/-- The load of slot `i` of `a` goes to slot `j` of `b`. -/
abbrev copyLoad (α ε : Type) [Flat α] [Load ε] (a b : ByteArray) (i j : Nat) : ByteArray := putLoad α ε (fun n _ => W a (loadOff α ε i + n)) b j

theorem Body.putLoad {b : ByteArray} (hb : Body α ε b) {g : (n : Nat) → n < Load.size ε → UInt64} {i : Nat} (hi : i ≤ cap α ε b) :
    Body α ε (putLoad α ε g b i) := hb.congr size_putLoad (putLoad_spec hb.toShape hi).2.1

theorem Moved.step {old new : ByteArray} {i : Nat} (hb : Body α ε old) (h : Moved α ε old new i) (hi : i < cap α ε old)
    (hn : slot α ε old i ≠ none) {j : Nat} (hj : j < Table.cap α ε new)
    (hs : StopsAt ε new (enc (readAt α old (slotOff α ε i))) j) :
    Moved α ε old (copyLoad α ε old (writeAt (readAt α old (slotOff α ε i)) new (slotOff α ε j)) i j) (i + 1) := by
  have hk := hb.enc_readAt hi hn
  generalize readAt α old (slotOff α ε i) = x at *
  have hx := (slot_eq_some.mp hk).2
  have hfree : slot α ε new j = none := by
    obtain ⟨d, rfl, hd⟩ := hs
    rcases hd.here with h1 | h1
    · exact h1
    · obtain ⟨j', hj', e⟩ := (h.has _).mp ⟨_, hj, h1⟩
      have := hb.good.inj (by omega) hi e hk
      omega
  have hu := used_le (f := slot α ε old) i
  have hc := h.twice
  have hp := place h.body hx hj hs hfree (by rw [h.used]; omega)
  have hw := slot_writeAt h.body.toShape hj hx
  have hl := loadAt_writeAt h.body.toShape hj (x := x)
  generalize writeAt x new (slotOff α ε j) = c at *
  have hj' : j ≤ cap α ε c := by rw [cap_congr hp.size]; exact Nat.le_of_lt hj
  have hq := putLoad_spec hp.body.toShape (g := fun n _ => W old (loadOff α ε i + n)) hj'
  have hd := hp.body.putLoad (g := fun n _ => W old (loadOff α ε i + n)) hj'
  have hz : (copyLoad α ε old c i j).size = c.size := size_putLoad
  have hf : slot α ε (copyLoad α ε old c i j) = slot α ε c := funext hq.2.1
  refine ⟨hi, hd, by rw [cap_congr hz, cap_congr hp.size, hc], by rw [cap_congr hz, hf, hp.used, h.used]; simp [Probe.used, hk], fun k => ?_, fun j' hj' y e => ?_⟩
  · rw [cap_congr hz, hf, hp.has, h.has]
    constructor
    · rintro (rfl | ⟨j', hj', e⟩)
      · exact ⟨i, by omega, hk⟩
      · exact ⟨j', by omega, e⟩
    · rintro ⟨j', hj', e⟩
      by_cases hij : j' = i
      · subst hij; exact .inl (by simpa [hk] using e.symm)
      · exact .inr ⟨j', by omega, e⟩
  · have hy := (slot_eq_some.mp e).2
    rw [idx_congr hz hq.2.1, hq.2.2]
    by_cases hji : j' = i
    · subst hji
      rw [ite_eq_left]
      · rfl
      · exact idx_eq hp.body (by rw [cap_congr hp.size]; exact hj) (by rw [hw, ← Option.some.inj (hk.symm.trans e)]; simp [put])
    · obtain ⟨h1, h2⟩ := idx_put h.body hp.body hp.size hw hfree hy ((h.has _).mpr ⟨j', by omega, e⟩)
      rw [h1, ite_eq_right h2, hl]
      exact h.load j' (by omega) y e

theorem stop_of_nil {b : ByteArray} (k : Key α) {i : Nat} (e : i = hashKey k % cap α ε b) : At ε b k i :=
  ⟨0, by rw [e, at', Nat.add_zero], fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- Where the element with these words is, or would go. -/
@[inline] def lookupU (α ε : Type) [Flat α] [Load ε] (g : (i : Nat) → i < words α → UInt64) (b : @& ByteArray) (hb : Body α ε b)
    (hf : b.size < USize.size) (hz : (Vector.ofFn fun i => g i.1 i.2) ≠ zero α) :
    {i : USize // i.toNat < cap α ε b ∧ StopsAt ε (α := α) b (Vector.ofFn fun i => g i.1 i.2) i.toNat} :=
  findU α ε g b (maskOf α ε b) hb.toShape hf rfl hb.exists_free hz (hashWords α g &&& maskOf α ε b)
    (by rw [and_mask hb.toShape hf]; exact Nat.mod_lt _ hb.pos)
    (stop_of_nil _ (by rw [and_mask hb.toShape hf, hashWords_eq]))

/-- The slot, for a table whose size does not fit a machine word. -/
def lookupN (b : ByteArray) (hb : Body α ε b) (k : Key α) : {i : Nat // i < cap α ε b ∧ StopsAt ε b k i} :=
  ⟨at' (cap α ε b) (hashKey k) (find (cap α ε b) (slot α ε b) (hashKey k) k), at'_lt hb.pos .., _, rfl,
    find_stops hb.exists_free ..⟩

@[specialize] def rehashU (α ε : Type) [Flat α] [Load ε] (old : @& ByteArray) (hb : Body α ε old) (hf : old.size < USize.size) (n : USize)
    (hn : n.toNat = cap α ε old) (i : USize) (new : ByteArray) (hm : Moved α ε old new i.toNat) (hf' : new.size < USize.size) :
    {new : ByteArray // Moved α ε old new (cap α ε old)} :=
  if h : i < n then
    have hi : i.toNat < cap α ε old := hn ▸ USize.lt_iff_toNat_lt.mp h
    have ho := offU_toNat hb.toShape hf hi
    have hs : 8 * ((offU α ε i).toNat + words α) ≤ old.size := by rw [ho]; exact hb.toShape.slot_le hi
    have hsucc : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, toNat_one]
      exact Nat.mod_eq_of_lt (show _ < USize.size by have := (hb.toShape.lt hf).2.1; omega)
    if h0 : eqU α (fun _ _ => 0) old (offU α ε i) hf hs then
      rehashU α ε old hb hf n hn (i + 1) new
        (hsucc ▸ hm.skip hi (by rw [slot_eq_none, ← ho]; exact eqU_iff.mp h0)) hf'
    else
      have hne : slot α ε old i.toNat ≠ none := by rw [Ne, slot_eq_none, ← ho]; exact fun h => h0 (eqU_iff.mpr h)
      have hk := slot_eq_some.mp (hb.enc_readAt hi hne)
      let x := readU α old (offU α ε i) hf hs
      have hx : x = readAt α old (slotOff α ε i.toNat) := by rw [← ho]; exact readU_eq
      let ⟨j, hj⟩ := lookupU α ε (wordOf x) new hm.body hf' (by rw [hx]; exact hk.2)
      have hjo := offU_toNat hm.body.toShape hf' hj.1
      let c := writeU x new (offU α ε j) hf' (by rw [hjo]; exact hm.body.toShape.slot_le hj.1)
      have hc : c = writeAt x new (slotOff α ε j.toNat) := by rw [← hjo]; exact writeU_eq
      have hz : c.size = new.size := by rw [hc, size_writeAt]
      have hlo := loadOffU_toNat hb.toShape hf (Nat.le_of_lt hi)
      have hlo' := loadOffU_toNat hm.body.toShape hf' (Nat.le_of_lt hj.1)
      have hd := copyLoadU_eq (ha := hf) (hb := by rw [hz]; exact hf') (hp := by rw [hlo]; exact hb.toShape.load_le (Nat.le_of_lt hi))
        (ho := by rw [hz, hlo']; exact hm.body.toShape.load_le (Nat.le_of_lt hj.1)) (b := c) hlo hlo'
      rehashU α ε old hb hf n hn (i + 1)
        (copyLoadU ε old c (loadOffU α ε i) (loadOffU α ε j) hf (by rw [hz]; exact hf') (by rw [hlo]; exact hb.toShape.load_le (Nat.le_of_lt hi))
          (by rw [hz, hlo']; exact hm.body.toShape.load_le (Nat.le_of_lt hj.1)))
        (by rw [hd, hsucc, hc, hx]; exact hm.step hb hi hne hj.1 (hx ▸ hj.2))
        (by rw [hd, size_putLoad, hz]; exact hf')
  else ⟨new, by
    have h1 := hm.le
    have h2 := mt USize.lt_iff_toNat_lt.mpr h
    exact (show i.toNat = cap α ε old by omega) ▸ hm⟩
termination_by cap α ε old - i.toNat
decreasing_by all_goals (rw [hsucc]; omega)

/-- `rehashU`, for a table whose size does not fit a machine word. -/
def rehashN (old : ByteArray) (hb : Body α ε old) (i : Nat) (new : ByteArray) (hm : Moved α ε old new i) :
    {new : ByteArray // Moved α ε old new (cap α ε old)} :=
  if hi : i < cap α ε old then
    if h0 : slot α ε old i = none then rehashN old hb (i + 1) new (hm.skip hi h0)
    else
      let ⟨j, hj⟩ := lookupN new hm.body (enc (readAt α old (slotOff α ε i)))
      rehashN old hb (i + 1) (copyLoad α ε old (writeAt (readAt α old (slotOff α ε i)) new (slotOff α ε j)) i j) (hm.step hb hi h0 hj.1 hj.2)
  else ⟨new, (show i = cap α ε old by have := hm.le; omega) ▸ hm⟩
termination_by cap α ε old - i

/-- An empty block with `c` slots. -/
def fresh (α ε : Type) [Flat α] [Load ε] (c : Nat) : ByteArray := Bytes.zeros (8 * (2 + Load.size ε + c * stride α ε))

theorem cap_fresh (c : Nat) : cap α ε (fresh α ε c) = c := by
  rw [cap, fresh, Bytes.zeros_size, Nat.mul_div_cancel_left _ (by decide), Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (show 0 < stride α ε from Nat.add_pos_left words_pos _)]

theorem slot_fresh (c i : Nat) : slot α ε (fresh α ε c) i = none := by
  rw [slot_eq_none]; simp [keyAt, zero, fresh]

theorem used_none (n : Nat) : used (fun _ => (none : Option (Key α))) n = 0 := by
  induction n <;> simp_all [used]

theorem fresh_body {c : Nat} (h : ∃ k, c = 2 ^ k) : Body α ε (fresh α ε c) := by
  have hf : slot α ε (fresh α ε c) = fun _ => none := funext (slot_fresh c)
  refine ⟨⟨by rw [cap_fresh, fresh, Bytes.zeros_size], by rw [cap_fresh]; exact h⟩, ?_, ?_, ?_⟩ <;> rw [cap_fresh, hf]
  · exact good_empty
  · rw [used_none]; obtain ⟨k, rfl⟩ := h; exact Nat.two_pow_pos k
  · exact fun k h => absurd h not_has_empty

theorem fresh_wf {c : Nat} (h : ∃ k, c = 2 ^ k) : WF α ε (fresh α ε c) := by
  refine ⟨fresh_body h, ?_, fun h => absurd (by simp [fresh]) h⟩
  rw [show slot α ε (fresh α ε c) = fun _ => none from funext (slot_fresh c), used_none]; simp [fresh]

/-- The same table with twice the slots. -/
structure Grown (α ε : Type) [Flat α] [Load ε] (b b' : ByteArray) : Prop where
  wf : WF α ε b'
  twice : cap α ε b' = 2 * cap α ε b
  used : used (slot α ε b') (cap α ε b') = used (slot α ε b) (cap α ε b)
  has : ∀ k, Has (cap α ε b') (slot α ε b') k ↔ Has (cap α ε b) (slot α ε b) k
  flag : W b' 1 = W b 1
  load : ∀ x : α, enc x = zero α ∨ Has (cap α ε b) (slot α ε b) (enc x) → loadAt α ε b' (idx ε b' x) = loadAt α ε b (idx ε b x)

theorem moved_zero {b : ByteArray} (h : WF α ε b) : Moved α ε b (fresh α ε (2 * cap α ε b)) 0 :=
  ⟨Nat.zero_le _, fresh_body (by obtain ⟨k, hk⟩ := h.toBody.toShape.pow; exact ⟨k + 1, by rw [hk, Nat.pow_succ, Nat.mul_comm]⟩), cap_fresh _,
    by rw [show slot α ε (fresh α ε (2 * cap α ε b)) = fun _ => none from funext (slot_fresh _)]
       rw [used_none]; rfl,
    fun k => ⟨by rintro ⟨_, _, e⟩; simp [slot_fresh] at e, by rintro ⟨_, h, _⟩; omega⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- With all the slots moved, the last load, the count and the flag make it the same table. -/
theorem Moved.grown {b c : ByteArray} (h : WF α ε b) (hm : Moved α ε b c (cap α ε b)) :
    Grown α ε b (setW (setW (copyLoad α ε b c (cap α ε b) (cap α ε c)) 0 (W b 0)) 1 (W b 1)) := by
  have hq := putLoad_spec hm.body.toShape (g := fun n _ => W b (loadOff α ε (cap α ε b) + n)) (Nat.le_refl _)
  have hd := hm.body.putLoad (g := fun n _ => W b (loadOff α ε (cap α ε b) + n)) (Nat.le_refl _)
  have hdz : (putLoad α ε (fun n _ => W b (loadOff α ε (cap α ε b) + n)) c (cap α ε c)).size = c.size := size_putLoad
  show Grown α ε b (setW (setW (putLoad α ε (fun n _ => W b (loadOff α ε (cap α ε b) + n)) c (cap α ε c)) 0 _) 1 _)
  generalize putLoad α ε (fun n _ => W b (loadOff α ε (cap α ε b) + n)) c (cap α ε c) = d at *
  have hr := hd.toShape.size
  have hz : (setW (setW d 0 (W b 0)) 1 (W b 1)).size = d.size := by simp
  have hsl : ∀ j, slot α ε (setW (setW d 0 (W b 0)) 1 (W b 1)) j = slot α ε d j := fun j => by
    rw [slot_setW (hd.toShape.congr (size_setW ..)) (by decide), slot_setW hd.toShape (by decide)]
  have hc : cap α ε (setW (setW d 0 (W b 0)) 1 (W b 1)) = cap α ε c := by rw [cap_congr hz, cap_congr hdz]
  have hf' : slot α ε (setW (setW d 0 (W b 0)) 1 (W b 1)) = slot α ε c := funext fun j => (hsl j).trans (hq.2.1 j)
  have h1 : W (setW (setW d 0 (W b 0)) 1 (W b 1)) 1 = W b 1 := by rw [W_setW _ (by simp; omega)]; rfl
  refine ⟨⟨hd.congr hz hsl, ?_, by rw [h1]; exact h.flag⟩, by rw [hc]; exact hm.twice, by rw [hc, hf']; exact hm.used,
    fun k => by rw [hc, hf', hm.has]; rfl, h1, fun x hx => ?_⟩
  · rw [W_setW _ (by simp; omega), W_setW _ (by omega), hc, hf', hm.used, h.count]; rfl
  · rw [loadAt_setW (hd.toShape.congr (size_setW ..)) (by decide), loadAt_setW hd.toShape (by decide), hq.2.2,
      idx_congr (hz.trans hdz) fun j => (hsl j).trans (hq.2.1 j)]
    by_cases h0 : enc x = zero α
    · rw [idx_zero h0, idx_zero h0, ite_eq_left rfl]; rfl
    · have h2 := hx.resolve_left h0
      have h3 := (has_idx h.toBody h0).mp h2
      have h4 := idx_lt h.toBody h0
      have h5 := idx_lt hm.body (x := x) h0
      rw [ite_eq_right (Nat.ne_of_lt h5)]
      exact hm.load _ h4 x h3

theorem slots_toNat {b : ByteArray} (hs : Shape α ε b) (hf : b.size < USize.size) : (maskOf α ε b + 1).toNat = cap α ε b := by
  rw [USize.toNat_add, maskOf_toNat hs hf, toNat_one, Nat.sub_add_cancel hs.cap_pos]
  exact Nat.mod_eq_of_lt (hs.lt hf).2.1

@[noinline, specialize] def copyLoadSlow (α ε : Type) [Flat α] [Load ε] (a : @& ByteArray) (b : ByteArray) (i j : Nat) : ByteArray := copyLoad α ε a b i j

/-- Copy the load of the all-zero key. -/
@[inline] def copyLast (a : @& ByteArray) (b : ByteArray) (ha : Shape α ε a) (hb : Shape α ε b) :
    {c : ByteArray // c = copyLoad α ε a b (cap α ε a) (cap α ε b)} :=
  if hf : Fits a ∧ Fits b then
    have hi := slots_toNat ha hf.1.lt
    have hj := slots_toNat hb hf.2.lt
    have hp := loadOffU_toNat ha hf.1.lt (Nat.le_of_eq hi)
    have ho := loadOffU_toNat hb hf.2.lt (Nat.le_of_eq hj)
    ⟨copyLoadU ε a b (loadOffU α ε (maskOf α ε a + 1)) (loadOffU α ε (maskOf α ε b + 1)) hf.1.lt hf.2.lt (by rw [hp, hi]; exact ha.load_le (Nat.le_refl _))
      (by rw [ho, hj]; exact hb.load_le (Nat.le_refl _)), by rw [copyLoadU_eq hp ho, hi, hj]⟩
  else ⟨copyLoadSlow α ε a b (cap α ε a) (cap α ε b), rfl⟩

/-- Twice the slots, with the elements and their loads put in again. -/
@[specialize] def grow (α ε : Type) [Flat α] [Load ε] (b : @& ByteArray) (h : WF α ε b) : {b' : ByteArray // Grown α ε b b'} :=
  let new := b.propagateMark (fresh α ε (2 * cap α ε b))
  let r : {new : ByteArray // Moved α ε b new (cap α ε b)} :=
    if hf : Fits b ∧ Fits new then
      rehashU α ε b h.toBody hf.1.lt (maskOf α ε b + 1) (slots_toNat h.toBody.toShape hf.1.lt) 0 new (moved_zero h) hf.2.lt
    else rehashN b h.toBody 0 new (moved_zero h)
  let ⟨c, hc⟩ := copyLast b r.1 h.toBody.toShape r.2.body.toShape
  ⟨setW (setW c 0 (W b 0)) 1 (W b 1), hc ▸ r.2.grown h⟩

/-! ## The set -/

/-- The elements of the set. -/
def Mem (ε : Type) [Load ε] (b : ByteArray) (x : α) : Prop := if enc x = zero α then W b 1 ≠ 0 else Has (cap α ε b) (slot α ε b) (enc x)

/-- How many there are. -/
def num (α ε : Type) [Flat α] [Load ε] (b : ByteArray) : Nat := used (slot α ε b) (cap α ε b) + if W b 1 = 0 then 0 else 1

/-- What inserting `x` does. -/
structure Inserted (ε : Type) [Load ε] (b : ByteArray) (x : α) (b' : ByteArray) : Prop where
  wf : WF α ε b'
  mem : ∀ y : α, Mem ε b' y ↔ y = x ∨ Mem ε b y
  num_new : ¬ Mem ε b x → num α ε b' = num α ε b + 1
  num_old : Mem ε b x → num α ε b' = num α ε b
  /-- each key keeps its load -/
  load : ∀ y : α, Mem ε b y → loadAt α ε b' (idx ε b' y) = loadAt α ε b (idx ε b y)

theorem mem_has {b : ByteArray} {x : α} (h : Mem ε b x) : enc x = zero α ∨ Has (cap α ε b) (slot α ε b) (enc x) := by
  unfold Mem at h; split at h
  · exact .inl ‹_›
  · exact .inr h

theorem slot_idx {b : ByteArray} (hb : Body α ε b) {x : α} (hx : enc x ≠ zero α) : Mem ε b x ↔ slot α ε b (idx ε b x) = some (enc x) := by
  rw [Mem, ite_eq_right hx, has_idx hb hx]

theorem Inserted.same {b : ByteArray} (h : WF α ε b) {x : α} (hm : Mem ε b x) : Inserted ε b x b :=
  ⟨h, fun y => ⟨.inr, by rintro (rfl | h) <;> assumption⟩, fun hn => absurd hm hn, fun _ => rfl, fun _ _ => rfl⟩

theorem insert_zero {b : ByteArray} (h : WF α ε b) {x : α} (hx : enc x = zero α) : Inserted ε b x (setW b 1 1) := by
  have hs := h.toBody.toShape
  have h8 := hs.size
  have hz : (setW b 1 1).size = b.size := by simp
  have hc := cap_congr (α := α) (ε := ε) hz
  have hf : slot α ε (setW b 1 1) = slot α ε b := funext (slot_setW hs (by decide) _)
  have h1 : W (setW b 1 1) 1 = 1 := by rw [W_setW _ (by omega)]; rfl
  have h0 : W (setW b 1 1) 0 = W b 0 := by rw [W_setW _ (by omega)]; rfl
  refine ⟨⟨h.toBody.congr hz fun j => congrFun hf j, by rw [h0, hc, hf]; exact h.count, fun _ => ⟨x, hx⟩⟩, fun y => ?_, fun hn => ?_, fun hm => ?_,
    fun y _ => by rw [loadAt_setW hs (by decide), idx_congr hz (congrFun hf)]⟩
  · unfold Mem
    rw [h1, hc, hf]
    by_cases hy : enc y = zero α
    · rw [ite_eq_left hy]; exact ⟨fun _ => .inl (enc_inj (hy.trans hx.symm)), fun _ => by decide⟩
    · simp only [hy, ite_false]
      exact ⟨.inr, fun h => h.resolve_left fun e => hy (e ▸ hx)⟩
  · have hn : W b 1 = 0 := by simpa [Mem, hx] using hn
    simp [num, h1, hc, hf, hn]
  · have hm : W b 1 ≠ 0 := by simpa [Mem, hx] using hm
    simp [num, h1, hc, hf, hm]

theorem mem_iff_slot {b : ByteArray} (hb : Body α ε b) {x : α} (hx : enc x ≠ zero α) {i : Nat} (hs : StopsAt ε b (enc x) i) :
    Mem ε b x ↔ slot α ε b i ≠ none := by
  obtain ⟨d, rfl, hd⟩ := hs
  rw [Mem, ite_eq_right hx, ← hb.good.has_iff hb.pos hd]
  rcases hd.here with h | h <;> simp [h]

theorem insert_new {b : ByteArray} (h : WF α ε b) {x : α} (hx : enc x ≠ zero α) {i : Nat} (hi : i < cap α ε b)
    (hs : StopsAt ε b (enc x) i) (hn : slot α ε b i = none) (room : Probe.used (slot α ε b) (cap α ε b) + 1 < cap α ε b) :
    Inserted ε b x (setW (writeAt x b (slotOff α ε i)) 0 (W b 0 + 1)) ∧ i = idx ε (setW (writeAt x b (slotOff α ε i)) 0 (W b 0 + 1)) x := by
  have hp := place h.toBody hx hi hs hn room
  have h8 := h.toBody.toShape.size
  have hw := slot_writeAt h.toBody.toShape hi hx
  have hl := loadAt_writeAt h.toBody.toShape hi (x := x)
  generalize writeAt x b (slotOff α ε i) = c at *
  have hz : (setW c 0 (W b 0 + 1)).size = c.size := by simp
  have hc := cap_congr (α := α) (ε := ε) hz
  have hf : slot α ε (setW c 0 (W b 0 + 1)) = slot α ε c := funext (slot_setW hp.body.toShape (by decide) _)
  have h0 : W (setW c 0 (W b 0 + 1)) 0 = W b 0 + 1 := by rw [W_setW _ (by rw [hp.size]; omega)]; rfl
  have h1 : W (setW c 0 (W b 0 + 1)) 1 = W b 1 := by
    rw [W_setW _ (by rw [hp.size]; omega), ite_eq_right (by decide), hp.head 1 (by decide)]
  have hnm : ¬ Mem ε b x := by rw [mem_iff_slot h.toBody hx hs]; simpa using hn
  refine ⟨⟨⟨hp.body.congr hz fun j => congrFun hf j, ?_, by rw [h1]; exact h.flag⟩, fun y => ?_, fun _ => ?_, fun hm => absurd hm hnm, fun y hy => ?_⟩, ?_⟩
  · rw [h0, hc, hf, hp.used, h.count]; simp
  · unfold Mem
    rw [h1, hc, hf, hp.has]
    by_cases hy : enc y = zero α
    · simp only [hy, ite_true]
      exact ⟨.inr, fun h => h.resolve_left fun e => hx (e ▸ hy)⟩
    · simp only [hy, ite_false]
      exact or_congr_left ⟨fun e => enc_inj e, fun e => e ▸ rfl⟩
  · unfold num
    rw [h1, hc, hf, hp.used]; omega
  · rw [loadAt_setW hp.body.toShape (by decide), hl, idx_congr hz (congrFun hf)]
    by_cases h0 : enc y = zero α
    · rw [idx_zero h0, idx_zero h0, cap_congr hp.size]
    · rw [(idx_put h.toBody hp.body hp.size hw hn h0 ((mem_has hy).resolve_left h0)).1]
  · rw [idx_congr hz (congrFun hf)]
    exact (idx_eq hp.body (by rw [cap_congr hp.size]; exact hi) (by rw [hw]; simp [put])).symm

theorem Grown.inserted {b c d : ByteArray} (h : Grown α ε b c) {x : α} (hi : Inserted ε c x d) : Inserted ε b x d := by
  have hm : ∀ y : α, Mem ε c y ↔ Mem ε b y := fun y => by unfold Mem; rw [h.flag, h.has]
  have hn : num α ε c = num α ε b := by unfold num; rw [h.used, h.flag]
  exact ⟨hi.wf, fun y => by rw [hi.mem, hm], fun h' => by rw [hi.num_new (by rwa [hm]), hn],
    fun h' => by rw [hi.num_old (by rwa [hm]), hn], fun y hy => by rw [hi.load y ((hm y).mpr hy), h.load y (mem_has hy)]⟩

/-- A table, and the slot of `x` in it. A table larger than memory has slots that no machine word counts, and `i` says nothing. -/
abbrev At? (ε : Type) [Load ε] (r : ByteArray × USize) (x : α) : Prop := r.1.size < USize.size → r.2.toNat = idx ε r.1 x

/-- `x`, which has the words `g`, goes into a free slot. -/
@[inline] def putU {b : ByteArray} (h : WF α ε b) (hf : b.size < USize.size) (g : (i : Nat) → i < words α → UInt64) (x : α) (hg : g = wordOf x) (hx : enc x ≠ zero α) (i : USize)
    (hi : i.toNat < cap α ε b ∧ StopsAt ε b (enc x) i.toNat) (hn : slot α ε b i.toNat = none)
    (room : Probe.used (slot α ε b) (cap α ε b) + 1 < cap α ε b) : {b' : ByteArray // Inserted ε b x b' ∧ i.toNat = idx ε b' x} :=
  have hs := h.toBody.toShape
  have ho := offU_toNat hs hf hi.1
  let c := getU b 0 hf (by have := hs.size; simp; omega)
  let b1 := writeWordsU g b (offU α ε i) hf (by rw [ho]; exact hs.slot_le hi.1)
  have h1 : b1.size = b.size := by rw [show b1 = _ from writeWordsU_eq hg, size_writeAt]
  ⟨setU b1 0 (c + 1) (by rw [h1]; exact hf) (by have := hs.size; simp; omega), by
    rw [setU_eq, show b1 = _ from writeWordsU_eq hg, ho, show c = _ from getU_eq]
    exact insert_new h hx hi.1 hi.2 hn room⟩

/-- Insert `x`, which is not in, after making room. -/
@[noinline, specialize] def growPut (ε : Type) [Load ε] (b : ByteArray) (h : WF α ε b) (x : α) (hx : enc x ≠ zero α) (hm : ¬ Mem ε b x) :
    {r : ByteArray × USize // Inserted ε b x r.1 ∧ At? ε r x} :=
  let ⟨c, hc⟩ := grow α ε b h
  have hb := hc.wf.toBody
  have room : Probe.used (slot α ε c) (cap α ε c) + 1 < cap α ε c := by
    have := h.toBody.free; rw [hc.used, hc.twice]; omega
  have hmc : ¬ Mem ε c x := by unfold Mem at hm ⊢; rwa [hc.flag, hc.has]
  if hf : Fits c then
    let ⟨i, hi⟩ := lookupU α ε (wordOf x) c hb hf.lt hx
    let ⟨d, hd⟩ := putU hc.wf hf.lt (wordOf x) x rfl hx i hi (by rw [mem_iff_slot hb hx hi.2] at hmc; exact Decidable.not_not.mp hmc) room
    ⟨(d, i), hc.inserted hd.1, fun _ => hd.2⟩
  else
    let ⟨i, hi⟩ := lookupN c hb (enc x)
    have hd := insert_new hc.wf hx hi.1 hi.2 (by rw [mem_iff_slot hb hx hi.2] at hmc; exact Decidable.not_not.mp hmc) room
    ⟨(setW (writeAt x c (slotOff α ε i)) 0 (W c 0 + 1), 0), hc.inserted hd.1, fun h => absurd (Fits.of_lt (by simpa using h)) hf⟩

theorem count_toNat {b : ByteArray} (h : WF α ε b) (hf : b.size < USize.size) :
    (W b 0).toUSize.toNat = used (slot α ε b) (cap α ε b) := by
  have h1 := (h.toBody.toShape.lt hf).2.1
  have h2 := used_le (f := slot α ε b) (cap α ε b)
  have h3 : USize.size ≤ UInt64.size := USize.size_le_uint64Size
  rw [h.count, UInt64.toNat_toUSize, UInt64.toNat_ofNat_of_lt' (by omega)]
  exact Nat.mod_eq_of_lt (show _ < USize.size by omega)

/-- `lookupN`, from code where `x` is still in registers. -/
@[inline] def lookupCold (b : ByteArray) (hb : Body α ε b) (x : α) : {i : Nat // i < cap α ε b ∧ StopsAt ε b (enc x) i} :=
  let ⟨i, hi⟩ := lookupN b hb (enc (cold x))
  ⟨i, cold_eq x ▸ hi⟩

/-- `growPut`, from code where `x` is still in registers. -/
@[inline] def growCold (ε : Type) [Load ε] (b : ByteArray) (h : WF α ε b) (x : α) (hx : enc x ≠ zero α) (hm : ¬ Mem ε b x) :
    {r : ByteArray × USize // Inserted ε b x r.1 ∧ At? ε r x} :=
  let ⟨c, hc⟩ := growPut ε b h (cold x) (by rwa [cold_eq]) (by rwa [cold_eq])
  ⟨c, cold_eq x ▸ hc⟩

theorem enc_words {g : (i : Nat) → i < words α → UInt64} {x : α} (hg : g = wordOf x) : (Vector.ofFn fun i => g i.1 i.2) = enc x := by subst hg; rfl

/-- What `insertWords` gives: whether `x` was in, the table with `x` in, and the slot of `x`. -/
structure Insertion (ε : Type) [Load ε] (b : ByteArray) (x : α) (r : Bool × ByteArray × USize) : Prop extends Inserted ε b x r.2.1 where
  old : r.1 = true ↔ Mem ε b x
  place : At? ε r.2 x

/-- Insert `x`, which has the words `g`. The load of a new key is whatever was in the slot. -/
@[inline] def insertWords (ε : Type) [Load ε] (b : ByteArray) (h : WF α ε b) (g : (i : Nat) → i < words α → UInt64) (x : Unit → α)
    (hg : g = wordOf (x ())) : {r : Bool × ByteArray × USize // Insertion ε b (x ()) r} :=
  have hs := h.toBody.toShape
  if hz : zeroWords g then
    have hz : enc (x ()) = zero α := isZero_iff.mp (by rw [isZero, ← hg]; exact hz)
    have hm : W b 1 ≠ 0 ↔ Mem ε b (x ()) := by rw [Mem, ite_eq_left hz]
    if hf : Fits b then
      ⟨(getU b 1 hf.lt (by have := hs.size; rw [toNat_one]; omega) != 0,
        setU b 1 1 hf.lt (by have := hs.size; rw [toNat_one]; omega), maskOf α ε b + 1),
        ⟨by rw [setU_eq, toNat_one]; exact insert_zero h hz, by rw [bne_iff_ne, getU_eq, toNat_one]; exact hm,
          fun _ => by simp only [setU_eq]; rw [slots_toNat hs hf.lt, idx_zero hz, cap_congr (size_setW ..)]⟩⟩
    else ⟨(W b 1 != 0, setW b 1 1, 0), insert_zero h hz, by rw [bne_iff_ne]; exact hm, fun h => absurd (Fits.of_lt (by simpa using h)) hf⟩
  else
    have hz : enc (x ()) ≠ zero α := fun h => hz (by have := isZero_iff.mpr h; rwa [isZero, ← hg] at this)
    if hf : Fits b then
      let ⟨i, hi⟩ := lookupU α ε g b h.toBody hf.lt (by rw [enc_words hg]; exact hz)
      have hi : i.toNat < cap α ε b ∧ StopsAt ε b (enc (x ())) i.toNat := enc_words hg ▸ hi
      have ho := offU_toNat hs hf.lt hi.1
      if hn : eqU α (fun _ _ => 0) b (offU α ε i) hf.lt (by rw [ho]; exact hs.slot_le hi.1) then
        have hn : slot α ε b i.toNat = none := by rw [slot_eq_none, ← ho]; exact eqU_iff.mp hn
        have hm : ¬ Mem ε b (x ()) := by rw [mem_iff_slot h.toBody hz hi.2]; simpa using hn
        if hr : (getU b 0 hf.lt (by have := hs.size; simp; omega)).toUSize < maskOf α ε b >>> 1 then
          let ⟨c, hc⟩ := putU h hf.lt g (x ()) hg hz i hi hn (by
            have := USize.lt_iff_toNat_lt.mp hr
            have h1 := h.toBody.pos
            rw [getU_eq, show (0 : USize).toNat = 0 from rfl, count_toNat h hf.lt, USize.toNat_shiftRight, maskOf_toNat hs hf.lt, toNat_one,
              Nat.mod_eq_of_lt (by have := System.Platform.le_numBits; omega), Nat.shiftRight_eq_div_pow] at this
            omega)
          ⟨(false, c, i), hc.1, by simp [hm], fun _ => hc.2⟩
        else
          let ⟨r, hr⟩ := growCold ε b h (x ()) hz hm
          ⟨(false, r), hr.1, by simp [hm], hr.2⟩
      else
        have hm := (mem_iff_slot h.toBody hz hi.2).mpr fun e => hn (eqU_iff.mpr (by rw [ho]; exact slot_eq_none.mp e))
        ⟨(true, b, i), .same h hm, by simp [hm], fun _ => hi.2.eq_idx h.toBody hz⟩
    else
      let ⟨i, hi⟩ := lookupCold b h.toBody (x ())
      if hn : slot α ε b i = none then
        have hm : ¬ Mem ε b (x ()) := by rw [mem_iff_slot h.toBody hz hi.2]; simpa using hn
        let ⟨r, hr⟩ := growCold ε b h (x ()) hz hm
        ⟨(false, r), hr.1, by simp [hm], hr.2⟩
      else
        have hm := (mem_iff_slot h.toBody hz hi.2).mpr hn
        ⟨(true, b, 0), .same h hm, by simp [hm], fun h => absurd (Fits.of_lt h) hf⟩

/-- The place of `x`, and whether it is taken. -/
@[inline] def locate (b : @& ByteArray) (h : WF α ε b) (hf : b.size < USize.size) (x : α) :
    {r : USize × Bool // r.1.toNat = idx ε b x ∧ (r.2 = true ↔ Mem ε b x)} :=
  have hs := h.toBody.toShape
  if hz : isZero x then
    ⟨(maskOf α ε b + 1, getU b 1 hf (by have := hs.size; rw [toNat_one]; omega) != 0), by
      have hz := isZero_iff.mp hz
      exact ⟨by rw [idx_zero hz, slots_toNat hs hf], by simp [Mem, hz, getU_eq, toNat_one]⟩⟩
  else
    have hz : enc x ≠ zero α := fun h => hz (isZero_iff.mpr h)
    let ⟨i, hi⟩ := lookupU α ε (wordOf x) b h.toBody hf hz
    ⟨(i, !eqU α (fun _ _ => 0) b (offU α ε i) hf (by rw [offU_toNat hs hf hi.1]; exact hs.slot_le hi.1)), by
      refine ⟨hi.2.eq_idx h.toBody hz, ?_⟩
      rw [mem_iff_slot h.toBody hz hi.2, Bool.not_eq_true', ← Bool.not_eq_true, eqU_iff, offU_toNat hs hf hi.1, Ne, slot_eq_none]; rfl⟩

/-- `contains`, for a table whose size does not fit a machine word. -/
@[noinline, specialize] def containsSlow (ε : Type) [Load ε] (b : @& ByteArray) (x : α) : Bool :=
  if enc x = zero α then W b 1 != 0 else (slot α ε b (idx ε b x)).isSome

theorem containsSlow_iff {b : ByteArray} (h : WF α ε b) {x : α} : containsSlow ε b x = true ↔ Mem ε b x := by
  unfold containsSlow
  split
  · rename_i hz; simp [Mem, hz]
  · rename_i hz
    have hs : StopsAt ε b (enc x) (idx ε b x) := by rw [idx, ite_eq_right hz]; exact ⟨_, rfl, find_stops h.toBody.exists_free _ _⟩
    rw [mem_iff_slot h.toBody hz hs, Option.isSome_iff_ne_none]

/-- `locate`, for a table of any size. -/
@[inline] def locateAny (b : @& ByteArray) (h : WF α ε b) (x : α) : {r : USize × Bool // At? ε (b, r.1) x ∧ (r.2 = true ↔ Mem ε b x)} :=
  if hf : Fits b then
    let ⟨r, hr⟩ := locate b h hf.lt x
    ⟨r, fun _ => hr.1, hr.2⟩
  else ⟨(0, containsSlow ε b (cold x)), fun h => absurd (Fits.of_lt h) hf, by rw [cold_eq]; exact containsSlow_iff h⟩

/-- Whether `x` is in. -/
@[inline] def contains (b : @& ByteArray) (h : WF α ε b) (x : α) : Bool :=
  let ⟨(_, full), _⟩ := locateAny b h x
  full

theorem contains_iff {b : ByteArray} {h : WF α ε b} {x : α} : contains b h x = true ↔ Mem ε b x := (locateAny b h x).2.2

/-- How many elements. -/
@[inline] def size (b : @& ByteArray) (h : WF α ε b) : Nat :=
  have h := h.toBody.toShape.size
  if hf : Fits b then
    (getU b 0 hf.lt (by simp; omega)).toNat + if getU b 1 hf.lt (by rw [toNat_one]; omega) == 0 then 0 else 1
  else num α ε b

theorem size_eq {b : ByteArray} {h : WF α ε b} : size b h = num α ε b := by
  unfold size
  dsimp only
  split
  · rename_i hf
    have h1 := (h.toBody.toShape.lt hf.lt).2.1
    have h2 := Probe.used_le (f := slot α ε b) (cap α ε b)
    have h3 : USize.size ≤ UInt64.size := USize.size_le_uint64Size
    simp only [getU_eq, toNat_one, beq_iff_eq]
    rw [show (0 : USize).toNat = 0 from rfl, h.count, UInt64.toNat_ofNat_of_lt' (by omega), num]
  · rfl

theorem not_mem_fresh {c : Nat} {x : α} : ¬ Mem ε (fresh α ε c) x := by
  unfold Mem
  split
  · simp [fresh]
  · rw [show slot α ε (fresh α ε _) = fun _ => none from funext (slot_fresh _)]; exact not_has_empty

theorem num_fresh {c : Nat} : num α ε (fresh α ε c) = 0 := by
  rw [num, show slot α ε (fresh α ε _) = fun _ => none from funext (slot_fresh _), used_none]; simp [fresh]

/-! ## All the elements -/

/-- The elements, in the order of their slots. -/
def toArray (α ε : Type) [Flat α] [Load ε] (b : ByteArray) : Array α :=
  let z : α := ofWords fun _ _ => 0
  Nat.fold (cap α ε b)
    (fun i _ out => if (slot α ε b i).isSome then out.push (readAt α b (slotOff α ε i)) else out)
    (if enc z = zero α ∧ W b 1 ≠ 0 then #[z] else #[])

theorem mem_fold_slots {b : ByteArray} {n : Nat} {start : Array α} {x : α} :
    x ∈ Nat.fold n (fun i _ out => if (slot α ε b i).isSome then out.push (readAt α b (slotOff α ε i)) else out) start ↔
      x ∈ start ∨ ∃ i < n, (slot α ε b i).isSome ∧ readAt α b (slotOff α ε i) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fold_succ]
    split
    · rename_i h
      rw [Array.mem_push, ih]
      constructor
      · rintro ((h1 | ⟨i, hi, h2⟩) | rfl)
        · exact .inl h1
        · exact .inr ⟨i, by omega, h2⟩
        · exact .inr ⟨n, by omega, h, rfl⟩
      · rintro (h1 | ⟨i, hi, h2, h3⟩)
        · exact .inl (.inl h1)
        · by_cases e : i = n
          · subst e; exact .inr h3.symm
          · exact .inl (.inr ⟨i, by omega, h2, h3⟩)
    · rename_i h
      rw [ih]
      constructor
      · rintro (h1 | ⟨i, hi, h2⟩)
        · exact .inl h1
        · exact .inr ⟨i, by omega, h2⟩
      · rintro (h1 | ⟨i, hi, h2, h3⟩)
        · exact .inl h1
        · by_cases e : i = n
          · subst e; exact absurd h2 h
          · exact .inr ⟨i, by omega, h2, h3⟩

theorem readAt_of_enc {b : ByteArray} {o : Nat} {x : α} (h : keyAt α b o = enc x) : readAt α b o = x := by
  rw [← ofWords_word x]
  unfold readAt
  congr 1
  funext i hi
  simpa [keyAt, enc] using congrArg (fun v => v[i]) h

theorem mem_toArray {b : ByteArray} (hw : WF α ε b) {x : α} : x ∈ toArray α ε b ↔ Mem ε b x := by
  have hw := hw.toBody
  unfold toArray
  dsimp only
  rw [mem_fold_slots]
  show _ ↔ Mem ε b x
  unfold Mem
  by_cases hx : enc x = zero α
  · rw [ite_eq_left hx]
    constructor
    · rintro (h | ⟨i, hi, h1, h2⟩)
      · split at h
        · rename_i hz; exact hz.2
        · simp at h
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h1
        obtain ⟨y, hy⟩ := hw.valid k ⟨i, hi, hk⟩
        have := slot_eq_some.mp hk
        rw [readAt_of_enc (this.1.trans hy.symm)] at h2
        subst h2; exact absurd (hy.symm.trans hx) this.2
    · intro h
      have e : (ofWords fun _ _ => 0 : α) = x := by
        rw [← ofWords_word x]
        congr 1
        funext i hi
        simpa [zero, enc] using (congrArg (fun v => v[i]) hx).symm
      left
      rw [ite_eq_left ⟨by rw [e]; exact hx, h⟩, e]; simp
  · rw [ite_eq_right hx]
    constructor
    · rintro (h | ⟨i, hi, h1, h2⟩)
      · split at h
        · rename_i hz
          rw [List.mem_toArray, List.mem_singleton] at h
          exact absurd (h ▸ hz.1) hx
        · simp at h
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h1
        obtain ⟨y, hy⟩ := hw.valid k ⟨i, hi, hk⟩
        have := slot_eq_some.mp hk
        rw [readAt_of_enc (this.1.trans hy.symm)] at h2
        subst h2; exact ⟨i, hi, by rw [hk, hy]⟩
    · rintro ⟨i, hi, h⟩
      exact .inr ⟨i, hi, by simp [h], readAt_of_enc (slot_eq_some.mp h).1⟩

theorem toArray_spec {b : ByteArray} (h : WF α ε b) : (toArray α ε b).toList.Nodup ∧ (toArray α ε b).size = num α ε b := by
  have hw := h.toBody
  have key {i} (hi : i < cap α ε b) (h : (slot α ε b i).isSome) :=
    hw.enc_readAt hi (Option.isSome_iff_ne_none.mp h)
  have hz {x : α} (h : x ∈ (if enc (ofWords fun _ _ => 0 : α) = zero α ∧ W b 1 ≠ 0 then
      #[(ofWords fun _ _ => 0 : α)] else #[])) : enc x = zero α := by
    split at h
    · rename_i hz; simp only [List.mem_toArray, List.mem_singleton] at h; exact h ▸ hz.1
    · simp at h
  rw [num, Nat.add_comm]
  unfold toArray
  dsimp only
  generalize hs : (if enc (ofWords fun _ _ => 0 : α) = zero α ∧ W b 1 ≠ 0 then
      #[(ofWords fun _ _ => 0 : α)] else #[]) = start at *
  have h0 : start.toList.Nodup ∧ start.size = if W b 1 = 0 then 0 else 1 := by
    subst hs
    by_cases h1 : W b 1 = 0
    · simp [h1]
    · obtain ⟨x, hx⟩ := h.flag h1
      have e : (ofWords fun _ _ => 0 : α) = x :=
        (congrArg ofWords (by funext i hi; simpa [zero, enc] using (congrArg (fun v => v[i]) hx).symm)).trans (ofWords_word x)
      simp [e, hx, h1]
  have go : ∀ n ≤ cap α ε b, ∃ out, out = Nat.fold n (fun i _ out =>
      if (slot α ε b i).isSome then out.push (readAt α b (slotOff α ε i)) else out) start ∧
      out.toList.Nodup ∧ out.size = (if W b 1 = 0 then 0 else 1) + Probe.used (slot α ε b) n := by
    intro n hn
    refine ⟨_, rfl, ?_⟩
    induction n with
    | zero => simpa [Probe.used] using h0
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [Nat.fold_succ]
      unfold Probe.used
      split
      · rename_i h
        have hk := key hn h
        refine ⟨?_, by rw [Array.size_push, h2, Nat.add_assoc]⟩
        rw [Array.toList_push, List.nodup_append]
        refine ⟨h1, by simp, fun x hx y hy e => ?_⟩
        rw [List.mem_singleton] at hy
        subst hy; subst e
        rcases mem_fold_slots.mp (Array.mem_toList_iff.mp hx) with h3 | ⟨i, hi, h3, h4⟩
        · exact (slot_eq_some.mp hk).2 (hz h3)
        · have hj := key (by omega) h3
          rw [h4] at hj
          exact absurd (hw.good.inj (by omega) hn hj hk) (by omega)
      · exact ⟨h1, by rw [h2]; rfl⟩
  obtain ⟨_, rfl, h⟩ := go _ (Nat.le_refl _); exact h

end Flat.Table

/-- A hash set of values that are stored directly. The interface follows `Std.HashSet`. -/
structure FlatSet (α : Type) [Flat α] where
  /-- the count, a flag for the all-zero value, and the slots -/
  bytes : ByteArray
  wf : Table.WF α Table.Alone bytes

namespace FlatSet

variable {α : Type} [Flat α]

/-- The slots of a table that takes `n` elements before it grows. At most half of them are ever used. -/
def slotsFor (n : Nat) : Nat := (2 * n + 2).nextPowerOfTwo

theorem slotsFor_pow {n : Nat} : ∃ k, slotsFor n = 2 ^ k := by unfold slotsFor; exact Nat.isPowerOfTwo_nextPowerOfTwo _

/-- An empty set with room for `n` elements before it first grows. -/
def emptyWithCapacity (n : Nat := 8) : FlatSet α :=
  ⟨Table.fresh α Table.Alone (slotsFor n), Table.fresh_wf slotsFor_pow⟩

/-- The same set. When the program runs with `LEAN_ABORT_ON_NONLINEAR` set, it stops at the first copy of this set that
comes from a second reference, as with `Std.HashSet.markLinear`. -/
@[never_extract, inline] def markLinear (s : FlatSet α) : FlatSet α := ⟨s.bytes.markLinear, s.wf⟩

@[simp, grind =] theorem markLinear_eq {s : FlatSet α} : s.markLinear = s := rfl

instance : EmptyCollection (FlatSet α) := ⟨emptyWithCapacity⟩
instance : Inhabited (FlatSet α) := ⟨∅⟩
instance : Membership α (FlatSet α) := ⟨fun s x => Table.Mem Table.Alone s.bytes x⟩

@[inline] def contains (s : @& FlatSet α) (x : α) : Bool := Table.contains s.bytes s.wf x

/-- Whether `x` is in, and the set with `x` in. One search does both. -/
@[inline] def containsThenInsert (s : FlatSet α) (x : α) : Bool × FlatSet α :=
  let ⟨b, h⟩ := s
  let r := Table.insertWords Table.Alone b h (wordOf x) (fun _ => x) rfl
  (r.1.1, ⟨r.1.2.1, r.2.wf⟩)

/-- `containsThenInsert` for a value whose words are at hand, so that `x` need not be made from them. -/
@[inline] def containsThenInsertWords (s : FlatSet α) (g : (i : Nat) → i < words α → UInt64) (x : Unit → α) (hg : g = wordOf (x ())) : Bool × FlatSet α :=
  let ⟨b, h⟩ := s
  let r := Table.insertWords Table.Alone b h g x hg
  (r.1.1, ⟨r.1.2.1, r.2.wf⟩)

theorem containsThenInsertWords_eq {s : FlatSet α} {g : (i : Nat) → i < words α → UInt64} {x : Unit → α} {hg} :
    s.containsThenInsertWords g x hg = s.containsThenInsert (x ()) := by subst hg; rfl

@[inline] def insert (s : FlatSet α) (x : α) : FlatSet α := (s.containsThenInsert x).2

/-- How many elements. -/
@[inline] def size (s : @& FlatSet α) : Nat := Table.size s.bytes s.wf

theorem size_eq {s : FlatSet α} : s.size = Table.num α Table.Alone s.bytes := Table.size_eq

@[inline] def isEmpty (s : @& FlatSet α) : Bool := s.size == 0

/-! ## What the operations do

The names are those of `Std.HashSet`. -/

theorem contains_iff_mem {s : FlatSet α} {x : α} : s.contains x = true ↔ x ∈ s := Table.contains_iff

/-- `contains` for `x ∈ s`. It is not `@[inline]`: Lean copies the code of an instance into a program before it specializes only if that code has no
branch, and else the search runs with one closure call for each word. -/
def containsFn (s : @& FlatSet α) (x : α) : Bool := s.contains x

@[inline] instance {s : FlatSet α} {x : α} : Decidable (x ∈ s) := decidable_of_iff (s.containsFn x = true) contains_iff_mem

theorem not_mem_emptyWithCapacity {n : Nat} {x : α} : ¬ x ∈ (emptyWithCapacity n : FlatSet α) := Table.not_mem_fresh

/-! `Flat.SetOps` gives the theorems the words of `Std.HashSet`. These are what it starts from. -/

theorem mem_insert' {s : FlatSet α} {x y : α} : y ∈ s.insert x ↔ y = x ∨ y ∈ s :=
  (Table.insertWords Table.Alone s.bytes s.wf (wordOf x) (fun _ => x) rfl).2.mem y

theorem containsThenInsert_fst {s : FlatSet α} {x : α} : (s.containsThenInsert x).1 = s.contains x := by
  rw [Bool.eq_iff_iff]; exact (Table.insertWords Table.Alone s.bytes s.wf (wordOf x) (fun _ => x) rfl).2.old.trans Table.contains_iff.symm

theorem containsThenInsert_snd {s : FlatSet α} {x : α} : (s.containsThenInsert x).2 = s.insert x := rfl

theorem size_insert' {s : FlatSet α} {x : α} : (s.insert x).size = if x ∈ s then s.size else s.size + 1 := by
  rw [size_eq, size_eq]
  split
  · exact (Table.insertWords Table.Alone s.bytes s.wf (wordOf x) (fun _ => x) rfl).2.num_old ‹_›
  · exact (Table.insertWords Table.Alone s.bytes s.wf (wordOf x) (fun _ => x) rfl).2.num_new ‹_›

/-! ## All the elements -/

/-- The elements, in the order of their slots. -/
def toArray (s : FlatSet α) : Array α := Table.toArray α Table.Alone s.bytes

@[simp] theorem mem_toArray {s : FlatSet α} {x : α} : x ∈ s.toArray ↔ x ∈ s := Table.mem_toArray s.wf

theorem toArray_spec {s : FlatSet α} : s.toArray.toList.Nodup ∧ s.toArray.size = s.size := by
  rw [size_eq]; exact Table.toArray_spec s.wf

/-- `toArray` lists each element once. -/
theorem nodup_toArray {s : FlatSet α} : s.toArray.toList.Nodup := toArray_spec.1

/-- `size` is the number of elements. -/
@[simp] theorem size_toArray {s : FlatSet α} : s.toArray.size = s.size := toArray_spec.2

/-- A set has at most as many elements as there are values, which shows that a search with one ends. -/
theorem size_le {s : FlatSet α} : s.size ≤ 2 ^ (64 * words α) := by
  let code (x : α) (k : Nat) (hk : k ≤ words α) : Nat := Nat.fold k (fun i h c => 2 ^ 64 * c + (word x i (by omega)).toNat) 0
  have lt (x k hk) : code x k hk < 2 ^ (64 * k) := by
    induction k with
    | zero => simp [code]
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := (word x k hk).toNat_lt
      have e : code x (k + 1) hk = 2 ^ 64 * code x k (by omega) + (word x k hk).toNat := by simp only [code, Nat.fold_succ]
      rw [e, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (64 * k))]
      have := Nat.mul_le_mul_left (2 ^ 64) h1
      omega
  have inj (x y k hk) (h : code x k hk = code y k hk) : ∀ i (hi : i < k), word x i (by omega) = word y i (by omega) := by
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      have h1 := (word x k hk).toNat_lt
      have h2 := (word y k hk).toNat_lt
      simp only [code, Nat.fold_succ] at h
      intro i hi
      by_cases e : i = k
      · subst e; exact UInt64.toNat_inj.mp (by omega)
      · exact ih (by omega) (by simp only [code]; omega) i (by omega)
  have h : (s.toArray.toList.map fun x => code x (words α) (Nat.le_refl _)).Nodup :=
    List.pairwise_map.mpr (nodup_toArray.imp fun hne e => hne (word_inj (inj _ _ _ (Nat.le_refl _) e)))
  have := h.length_le_of_subset (l₂ := List.range (2 ^ (64 * words α))) fun c hc => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact List.mem_range.mpr (lt _ _ (Nat.le_refl _))
  simpa using this

/-! ## A set in parts

A set that several threads fill together is cut into `k` smaller sets. Each element has one part it can be in. -/

/-- The part of `x`. It uses other bits of the hash than the slot does. -/
@[inline] def part (k : Nat) (x : α) : Nat := ((Table.hashWords64 α (wordOf x) >>> 40) % UInt64.ofNat k).toNat

/-- Sort the elements of `xs` by their part. -/
@[specialize] def split (k : Nat) (xs : @& FlatArray α) : Array (FlatArray α) := Id.run do
  let mut out := Array.replicate k ∅
  for x in xs do
    out := out.modify (part k x) (·.push x)
  return out

theorem split_eq {k : Nat} {xs : FlatArray α} :
    split k xs = xs.toArray.toList.foldl (fun out x => out.modify (part k x) (·.push x)) (Array.replicate k ∅) := by
  simp [split, FlatArray.forIn_eq_forIn_toArray]

theorem size_split {k : Nat} {xs : FlatArray α} : (split k xs).size = k := by
  have : ∀ (l : List α) (out : Array (FlatArray α)),
      (l.foldl (fun out x => out.modify (part k x) (·.push x)) out).size = out.size := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => intro out; rw [List.foldl_cons, ih, Array.size_modify]
  rw [split_eq, this, Array.size_replicate]

theorem mem_split {k : Nat} {xs : FlatArray α} {j : Nat} (h : j < (split k xs).size) {x : α} :
    x ∈ (split k xs)[j] ↔ x ∈ xs ∧ part k x = j := by
  have : ∀ (l : List α) (out : Array (FlatArray α)) (h : j < (l.foldl (fun out x => out.modify (part k x) (·.push x)) out).size)
      (h' : j < out.size), x ∈ (l.foldl (fun out x => out.modify (part k x) (·.push x)) out)[j] ↔ x ∈ out[j] ∨ (x ∈ l ∧ part k x = j) := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro out h h'
      simp only [List.foldl_cons] at h ⊢
      rw [ih _ h (by simpa using h'), Array.getElem_modify]
      split
      · rw [FlatArray.mem_push, List.mem_cons]; grind
      · rw [List.mem_cons]; grind
  have hk : j < k := by rwa [size_split] at h
  simp only [split_eq]
  rw [this _ _ _ (by simpa using hk), FlatArray.mem_def (a := xs), ← Array.mem_toList_iff]
  simp

/-! ## Many at once

Each search in a large set waits for memory once. `insertNew` first reads the slots of all the elements in one loop, so that the
processor waits for many of them at the same time. The reading has no effect on the result. -/

/-- Always 0. It must be written with its argument: the compiler takes out an argument that the definition does not use, also one of a
function that is not inlined, and then takes out the reads that gave it. -/
@[noinline] def sink (x : UInt64) : USize := (x >>> 32 >>> 32).toUSize

theorem sink_eq (x : UInt64) : sink x = 0 := by
  have : x >>> 32 >>> 32 = 0 := by
    apply UInt64.toNat_inj.mp
    have := x.toNat_lt
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    omega
  rw [sink, this]; rfl

@[specialize] def touchU (xs : @& FlatArray α) (hx : xs.bytes.size < USize.size) (b : @& ByteArray) (hs : Table.Shape α Table.Alone b)
    (hf : b.size < USize.size) (mask : USize) (hm : mask = Table.maskOf α Table.Alone b) (n : USize) (hn : n.toNat ≤ xs.size)
    (i : USize) (acc : UInt64) : UInt64 :=
  if h : i < n then
    let j := Table.hashWords α (xs.ugetWords i (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hn) hx) &&& mask
    have hj : j.toNat < Table.cap α Table.Alone b := by rw [show j = _ &&& mask from rfl, hm, Table.and_mask hs hf]; exact Nat.mod_lt _ hs.cap_pos
    touchU xs hx b hs hf mask hm n hn (i + 1) (acc ^^^ getU b (Table.offU α Table.Alone j) hf (by
      have := hs.slot_le hj
      have := words_pos (α := α)
      rw [Table.offU_toNat hs hf hj]; omega))
  else acc
termination_by n.toNat - i.toNat
decreasing_by have := USize.lt_iff_toNat_lt.mp h; rw [FlatArray.succ_toNat h]; omega

/-- Read the slots of the elements from `i` up to `n`. Not for elements of more than two words, where a second hash costs more than the wait. -/
@[specialize] def touchNew (xs : @& FlatArray α) (hx : xs.bytes.size < USize.size) (s : @& FlatSet α) (n : USize) (hn : n.toNat ≤ xs.size)
    (i : USize) : USize :=
  if hf : Fits s.bytes then
    if words α ≤ 2 then sink (touchU xs hx s.bytes s.wf.toBody.toShape hf.lt (Table.maskOf α Table.Alone s.bytes) rfl n hn i 0) else 0
  else 0

/-- One element of `insertNew`. -/
@[inline] def insertNew1 (r : FlatSet α × FlatArray α) (x : α) : FlatSet α × FlatArray α :=
  (r.1.insert x, if r.1.contains x then r.2 else r.2.push x)

/-- `insertNew1` with one search, which leaves no reference to the old set. -/
@[inline] def insertNew1' (r : FlatSet α × FlatArray α) (x : α) : FlatSet α × FlatArray α :=
  let (s, out) := r
  let (b, s) := s.containsThenInsert x
  (s, if b then out else out.push x)

theorem insertNew1'_eq : insertNew1' (α := α) = insertNew1 := by
  funext ⟨s, out⟩ x
  simp only [insertNew1', insertNew1, ← containsThenInsert_fst, ← containsThenInsert_snd]

@[specialize] def insertNewU (xs : @& FlatArray α) (hx : xs.bytes.size < USize.size) (n : USize) (hn : n.toNat ≤ xs.size)
    (i : USize) (s : FlatSet α) (out : FlatArray α) : FlatSet α × FlatArray α :=
  if h : i < n then
    have hi := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hn
    let (old, s) := s.containsThenInsertWords (xs.ugetWords i hi hx) (fun _ => xs.uget i hi hx) FlatArray.ugetWords_eq
    if old then insertNewU xs hx n hn (i + 1) s out
    else insertNewU xs hx n hn (i + 1) s (out.pushWords (xs.ugetWords i hi hx) (fun _ => xs.uget i hi hx) FlatArray.ugetWords_eq)
  else (s, out)
termination_by n.toNat - i.toNat
decreasing_by all_goals (have := USize.lt_iff_toNat_lt.mp h; rw [FlatArray.succ_toNat h]; omega)

/-- How many slots to read ahead: enough to be worth it, and few enough to stay in the cache. -/
@[inline] def blockU (n i : USize) : USize := if n - i ≤ 1024 then n else i + 1024

theorem lt_blockU {n i : USize} (h : i < n) : i.toNat < (blockU n i).toNat ∧ (blockU n i).toNat ≤ n.toNat := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 : (n - i).toNat = n.toNat - i.toNat := USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))
  have h3 : (1024 : USize).toNat = 1024 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
  have h4 := n.toNat_lt_size
  unfold blockU
  split
  · omega
  · rename_i hh
    have hh := mt USize.le_iff_toNat_le.mpr hh
    rw [USize.toNat_add, h3, Nat.mod_eq_of_lt (by have : USize.size = 2 ^ System.Platform.numBits := rfl; omega)]
    omega

@[specialize] def insertBlocksU (xs : @& FlatArray α) (hx : xs.bytes.size < USize.size) (n : USize) (hn : n.toNat ≤ xs.size)
    (i : USize) (s : FlatSet α) (out : FlatArray α) : FlatSet α × FlatArray α :=
  if h : i < n then
    let e := blockU n i
    have he := lt_blockU h
    let skip := touchNew xs hx s e (Nat.le_trans he.2 hn) i
    let (s, out) := insertNewU xs hx e (Nat.le_trans he.2 hn) (i + skip) s out
    insertBlocksU xs hx n hn e s out
  else (s, out)
termination_by n.toNat - i.toNat
decreasing_by have := USize.lt_iff_toNat_lt.mp h; have := lt_blockU h; omega

/-- Put the elements of `xs` into the set, and add those that were not in it to `out`, in order. -/
@[specialize] def insertNew (s : FlatSet α) (xs : @& FlatArray α) (out : FlatArray α) : FlatSet α × FlatArray α :=
  if h : Fits xs.bytes then
    let n := Buf.countU xs.wf
    insertBlocksU xs h.lt n (by rw [FlatArray.size_eq]; exact Nat.le_of_eq (Buf.countU_toNat _ h.lt)) 0 s out
  else xs.toArray.toList.foldl insertNew1' (s, out)

theorem insertNewU_eq {xs : FlatArray α} {hx n hn i} {s : FlatSet α} {out : FlatArray α} :
    insertNewU xs hx n hn i s out = ((xs.toArray.toList.take n.toNat).drop i.toNat).foldl insertNew1 (s, out) := by
  have hd : ∀ i, (h : i < n) → (xs.toArray.toList.take n.toNat).drop i.toNat =
      xs.uget i (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hn) hx :: (xs.toArray.toList.take n.toNat).drop (i + 1).toNat := fun i h => by
    have hi : i.toNat < (xs.toArray.toList.take n.toNat).length := by
      have := USize.lt_iff_toNat_lt.mp h
      simp; omega
    rw [List.drop_eq_getElem_cons hi, FlatArray.succ_toNat h]
    simp [FlatArray.uget_eq, FlatArray.getElem_eq]
  fun_induction insertNewU xs hx n hn i s out with
  | case1 i s out h hi s' he ih =>
    rw [containsThenInsertWords_eq] at he
    rw [hd i h, ih, List.foldl_cons]
    have h1 : s.contains (xs.uget i hi hx) = true := by rw [← containsThenInsert_fst, he]
    have h2 : s.insert (xs.uget i hi hx) = s' := by rw [← containsThenInsert_snd, he]
    simp only [insertNew1]; rw [h1, h2]; rfl
  | case2 i s out h hi o s' he hh ih =>
    rw [containsThenInsertWords_eq] at he
    rw [hd i h, ih, List.foldl_cons, FlatArray.pushWords_eq]
    have h1 : ¬ s.contains (xs.uget i hi hx) = true := by rw [← containsThenInsert_fst, he]; exact hh
    have h2 : s.insert (xs.uget i hi hx) = s' := by rw [← containsThenInsert_snd, he]
    simp only [insertNew1]; rw [ite_eq_right h1, h2]
  | case3 i s out h =>
    rw [List.drop_eq_nil_of_le (by have := mt USize.lt_iff_toNat_lt.mpr h; simp; omega)]; rfl

theorem touchNew_eq {xs : FlatArray α} {hx n hn i} {s : FlatSet α} : touchNew xs hx s n hn i = 0 := by
  unfold touchNew; repeat split
  · exact sink_eq _
  all_goals rfl

theorem insertBlocksU_eq {xs : FlatArray α} {hx n hn i} {s : FlatSet α} {out : FlatArray α} :
    insertBlocksU xs hx n hn i s out = ((xs.toArray.toList.take n.toNat).drop i.toNat).foldl insertNew1 (s, out) := by
  fun_induction insertBlocksU xs hx n hn i s out with
  | case1 i s out h e he skip s' out' hh ih =>
    rw [ih, ← hh, insertNewU_eq, show i + skip = i by simp [skip, touchNew_eq], ← List.foldl_append]
    congr 1
    have h1 : i.toNat < e.toNat := he.1
    have h2 : e.toNat ≤ n.toNat := he.2
    generalize xs.toArray.toList = l
    rw [show l.take e.toNat = (l.take n.toNat).take e.toNat by rw [List.take_take, Nat.min_eq_left h2]]
    generalize l.take n.toNat = l
    rw [List.drop_take, show l.drop e.toNat = (l.drop i.toNat).drop (e.toNat - i.toNat) by
      rw [List.drop_drop]; congr 1; omega]
    exact (List.take_append_drop ..)
  | case2 i s out h =>
    rw [List.drop_eq_nil_of_le (by have := mt USize.lt_iff_toNat_lt.mpr h; simp; omega)]; rfl

theorem insertNew_eq_foldl {s : FlatSet α} {xs out : FlatArray α} :
    s.insertNew xs out = xs.toArray.toList.foldl insertNew1 (s, out) := by
  unfold insertNew
  split
  · rw [insertBlocksU_eq, Buf.countU_toNat _ (Fits.lt ‹_›), ← FlatArray.size_eq, List.take_of_length_le (by simp)]; rfl
  · rw [insertNew1'_eq]

@[grind =] theorem mem_insertNew {s : FlatSet α} {xs out : FlatArray α} {y : α} : y ∈ (s.insertNew xs out).1 ↔ y ∈ s ∨ y ∈ xs := by
  rw [insertNew_eq_foldl, FlatArray.mem_def, ← Array.mem_toList_iff]
  generalize xs.toArray.toList = l
  induction l generalizing s out with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, insertNew1, ih, mem_insert', List.mem_cons, or_assoc, or_left_comm]

/-- `out` gets exactly the elements that are new to the set. -/
@[grind =] theorem mem_insertNew_out {s : FlatSet α} {xs out : FlatArray α} {y : α} :
    y ∈ (s.insertNew xs out).2 ↔ y ∈ out ∨ (y ∈ xs ∧ ¬ y ∈ s) := by
  rw [insertNew_eq_foldl, FlatArray.mem_def (a := xs), ← Array.mem_toList_iff]
  generalize xs.toArray.toList = l
  induction l generalizing s out with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, insertNew1, ih, mem_insert', List.mem_cons]
    by_cases hx : s.contains x = true
    · have hx' := contains_iff_mem.mp hx
      rw [ite_eq_left hx]; grind
    · have hx' := mt contains_iff_mem.mpr hx
      rw [ite_eq_right hx, FlatArray.mem_push]; grind

/-- Every element that enters the set enters `out` once. -/
theorem size_insertNew {s : FlatSet α} {xs out : FlatArray α} :
    (s.insertNew xs out).1.size + out.size = s.size + (s.insertNew xs out).2.size := by
  rw [insertNew_eq_foldl]
  generalize xs.toArray.toList = l
  induction l generalizing s out with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, insertNew1]
    have := ih (s := s.insert x) (out := if s.contains x then out else out.push x)
    rw [size_insert'] at this
    by_cases hx : s.contains x = true
    · rw [ite_eq_left (contains_iff_mem.mp hx)] at this; simp only [hx, ite_true] at *; exact this
    · rw [ite_eq_right (mt contains_iff_mem.mpr hx)] at this
      simp only [hx, ite_false, FlatArray.size_push, Bool.false_eq_true] at *; omega

grind_pattern size_insertNew => (s.insertNew xs out).1.size

end FlatSet
