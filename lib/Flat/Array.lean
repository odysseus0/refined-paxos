module

public import Flat.Class

@[expose] public section

/-! # Arrays that store their elements directly

`FlatArray α` has the interface of `Array α`. The elements are written into one block of memory by `Flat α`, so an array of
records is one object. The type has one field, so the compiler represents it by that field and adds no object of its own.

The block holds the number of elements and then the elements, with room for more. Adding one writes it in place when there is
room, and otherwise makes more room. A block that has to move gets twice the memory. -/

open Flat

namespace Flat.Buf

variable {α : Type} [Flat α]

/-- The room, in elements. -/
def cap (α : Type) [Flat α] (b : ByteArray) : Nat := (b.size / 8 - 1) / words α

/-- The number of elements, which is the first word. A block of `USize.size` bytes or more exists only in the logic. Its first
word says 0, and it is always full. So a machine-word index below the first word is an index of an element, in a block whose offsets
are machine words, and one comparison checks both. -/
def count (α : Type) [Flat α] (b : ByteArray) : Nat := if b.size < USize.size then (W b 0).toNat else cap α b

def offset (α : Type) [Flat α] (i : Nat) : Nat := 1 + i * words α

structure WF (α : Type) [Flat α] (b : ByteArray) : Prop where
  size : b.size = 8 * (1 + cap α b * words α)
  le : count α b ≤ cap α b
  big : ¬ b.size < USize.size → W b 0 = 0
  clean : ∀ i < count α b, CleanAt α b (offset α i)

theorem cap_congr {b c : ByteArray} (h : c.size = b.size) : cap α c = cap α b := by simp [cap, h]

theorem cap_of_size {b : ByteArray} {c : Nat} (h : b.size = 8 * (1 + c * words α)) : cap α b = c := by
  rw [cap, h, Nat.mul_div_cancel_left _ (by decide), Nat.add_sub_cancel_left, Nat.mul_div_cancel _ words_pos]

theorem WF.slot_le {b : ByteArray} (h : WF α b) {i : Nat} (hi : i < cap α b) : 8 * (offset α i + words α) ≤ b.size := by
  rw [h.size, offset, Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)

theorem offset_disj {i j : Nat} (h : i ≠ j) : offset α i + words α ≤ offset α j ∨ offset α j + words α ≤ offset α i := by
  unfold offset
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := Nat.mul_le_mul_right (words α) (show i + 1 ≤ j from h)
    rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right (words α) (show j + 1 ≤ i from h)
    rw [Nat.succ_mul] at this; omega

theorem WF.cap_lt {b : ByteArray} (h : WF α b) : cap α b < b.size := by
  have h1 := h.size
  have h2 := Nat.le_mul_of_pos_right (cap α b) (words_pos (α := α))
  omega

theorem count_eq {b : ByteArray} (h : b.size < USize.size) : count α b = (W b 0).toNat := by simp [count, h]

theorem toNat_one : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)

@[inline] def offU (α : Type) [Flat α] (i : USize) : USize := 1 + i * USize.ofNat (words α)

theorem offU_toNat {i : USize} {n : Nat} (hn : n < USize.size) (h : 8 * (offset α i.toNat + words α) ≤ n) :
    (offU α i).toNat = offset α i.toNat := by
  unfold offset at h
  have e : (i * USize.ofNat (words α)).toNat = i.toNat * words α := by
    rw [USize.toNat_mul, USize.toNat_ofNat_of_lt' (by omega)]
    exact Nat.mod_eq_of_lt (show _ < USize.size by omega)
  rw [offU, USize.toNat_add, toNat_one, e]
  exact Nat.mod_eq_of_lt (show _ < USize.size by omega)

/-- The first word. -/
@[inline] def countU {b : @& ByteArray} (h : WF α b) : USize :=
  (b.ugetUInt64LE 0 (by have := h.size; simp; omega)).toUSize

theorem countU_eq {b : ByteArray} (h : WF α b) : countU h = (W b 0).toUSize := by rw [countU, Bytes.ugetUInt64LE_eq_rd]; rfl

theorem countU_toNat {b : ByteArray} (h : WF α b) (hf : b.size < USize.size) : (countU h).toNat = count α b := by
  have h1 := h.le
  have h2 := h.cap_lt
  rw [countU_eq, UInt64.toNat_toUSize, ← count_eq (α := α) hf]
  exact Nat.mod_eq_of_lt (show _ < USize.size by omega)

theorem lt_countU {b : ByteArray} (h : WF α b) {i : USize} (hi : i < countU h) : b.size < USize.size ∧ i.toNat < count α b := by
  rw [USize.lt_iff_toNat_lt] at hi
  by_cases hf : b.size < USize.size
  · exact ⟨hf, countU_toNat h hf ▸ hi⟩
  · rw [countU_eq, h.big hf] at hi; exact absurd hi (Nat.not_lt_zero _)

/-- What a block holds is what the reads below its count give. -/
def item (α : Type) [Flat α] (b : ByteArray) (i : Nat) : α := readAt α b (offset α i)

/-- The words of element `i`, where they are. -/
@[inline] def wordAt (b : @& ByteArray) (hw : WF α b) (hf : b.size < USize.size) (i : USize) (h : i.toNat < count α b) :
    (k : Nat) → k < words α → UInt64 :=
  wordU b (offU α i) hf (by have hs := hw.slot_le (Nat.lt_of_lt_of_le h hw.le); rw [offU_toNat hf hs]; exact hs)

theorem wordAt_eq {b : ByteArray} {hw : WF α b} {hf i h} : wordAt b hw hf i h = wordOf (item α b i.toNat) := by
  have hs := hw.slot_le (Nat.lt_of_lt_of_le h hw.le)
  have ho := offU_toNat hf hs
  funext k hk
  rw [wordAt, wordU, getU_eq, add_toNat (n := b.size) (by rw [ho]; omega) (by omega), ho, hw.clean _ h]; rfl

/-- What adding `x` at the end does. -/
structure Pushed (b : ByteArray) (x : α) (b' : ByteArray) : Prop where
  wf : WF α b'
  count : count α b' = count α b + 1
  words : ∀ i h, W b' (offset α (Buf.count α b) + i) = word x i h
  old : ∀ j, 1 ≤ j → j < offset α (Buf.count α b) → W b' j = W b j

theorem word_index {x : α} {i j : Nat} {hi hj} (h : i = j) : word x i hi = word x j hj := by subst h; rfl

theorem offset_lt {i n k : Nat} (h : i < n) (hk : k < words α) : 1 ≤ offset α i + k ∧ offset α i + k < offset α n := by
  have := Nat.mul_le_mul_right (words α) (show i + 1 ≤ n from h)
  rw [Nat.succ_mul] at this; unfold offset; omega

theorem Pushed.last {b b' : ByteArray} {x : α} (h : Pushed b x b') : item α b' (Buf.count α b) = x :=
  (congrArg ofWords (funext fun i => funext fun hi => h.words i hi)).trans (ofWords_word x)

theorem Pushed.rest {b b' : ByteArray} {x : α} (h : Pushed b x b') (i : Nat) (hi : i < Buf.count α b) : item α b' i = item α b i :=
  readAt_congr fun _ hk => h.old _ (offset_lt hi hk).1 (offset_lt hi hk).2

theorem item_congr {b c : ByteArray} {i : Nat} (h : ∀ j, offset α i ≤ j → j < offset α i + words α → W b j = W c j) :
    item α b i = item α c i := readAt_congr fun k hk => h _ (by omega) (by omega)

/-- The new words are clean, and so are the old ones. -/
theorem push_clean {b b' : ByteArray} {x : α} (h : WF α b) (hw : ∀ i h, W b' (offset α (count α b) + i) = word x i h)
    (ho : ∀ j, 1 ≤ j → j < offset α (count α b) → W b' j = W b j) : ∀ i < count α b + 1, CleanAt α b' (offset α i) := fun i hi => by
  by_cases e : i < count α b
  · exact (h.clean i e).congr fun k hk => ho _ (offset_lt e hk).1 (offset_lt e hk).2
  · obtain rfl : i = count α b := by omega
    exact cleanAt_of_words hw

/-- Store after the last element of a block that has room. -/
theorem pushed {b : ByteArray} (h : WF α b) (hr : count α b < cap α b) (hf : b.size < USize.size) (x : α) :
    Pushed b x (setW (writeAt x b (offset α (count α b))) 0 (UInt64.ofNat (count α b + 1))) := by
  have hs := h.slot_le hr
  have hz := h.size
  have hlt := h.cap_lt
  have h64 := USize.size_le_uint64Size
  generalize hc : writeAt x b (offset α (count α b)) = c
  have hcz : c.size = b.size := by rw [← hc, size_writeAt]
  have hsz : (setW c 0 (UInt64.ofNat (count α b + 1))).size = b.size := by rw [size_setW, hcz]
  have hcap := cap_congr (α := α) hsz
  have hW := W_setW (b := c) (i := 0) (UInt64.ofNat (count α b + 1)) (by rw [hcz]; omega)
  have hn : count α (setW c 0 (UInt64.ofNat (count α b + 1))) = count α b + 1 := by
    rw [count_eq (by rw [hsz]; exact hf), hW, ite_eq_left rfl, UInt64.toNat_ofNat_of_lt' (by omega)]
  have ho : 1 ≤ offset α (count α b) := Nat.le_add_right ..
  have h1 : ∀ i h, W (setW c 0 (UInt64.ofNat (count α b + 1))) (offset α (count α b) + i) = word x i h := fun i hi => by
    rw [hW, ite_eq_right (by omega), ← hc, W_writeAt hs, dite_eq_left (by omega)]; exact word_index (Nat.add_sub_cancel_left ..)
  have h2 : ∀ j, 1 ≤ j → j < offset α (count α b) → W (setW c 0 (UInt64.ofNat (count α b + 1))) j = W b j := fun j h1 h2 => by
    rw [hW, ite_eq_right (by omega), ← hc, W_writeAt hs, dite_eq_right (by omega)]
  exact ⟨⟨by rw [hsz, hcap, hz], by rw [hn, hcap]; exact hr, fun h => absurd (by rw [hsz]; exact hf) h, by rw [hn]; exact push_clean h h1 h2⟩, hn, h1, h2⟩

/-- A block with the contents of `b` and at least this much room. -/
structure Grown (α : Type) [Flat α] (b b' : ByteArray) : Prop where
  wf : WF α b'
  small : b'.size < USize.size
  count : count α b' = count α b
  room : Buf.count α b < Buf.cap α b'
  old : ∀ j < offset α (Buf.count α b), W b' j = W b j

theorem shr3 {b : ByteArray} (hf : b.size < USize.size) : (b.usize >>> 3).toNat = b.size / 8 := by
  have h3 : (3 : USize).toNat = 3 :=
    USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)
  have h32 := System.Platform.le_numBits
  rw [USize.toNat_shiftRight, h3, Nat.mod_eq_of_lt (by omega : 3 < System.Platform.numBits), ByteArray.usize,
    USize.toNat_ofNat_of_lt' hf, Nat.shiftRight_eq_div_pow]

theorem W_extract {b : ByteArray} {n i : Nat} (hn : n ≤ b.size) (h : 8 * i + 8 ≤ n) : W (b.extract 0 n) i = W b i :=
  Bytes.rd_congr _ _ _ fun j h1 h2 => by
    rw [Bytes.get!_eq, Bytes.get!_eq, getElem!_pos _ j (by rw [ByteArray.size_extract]; omega), getElem!_pos _ j (by omega),
      ByteArray.getElem_extract]
    simp

/-- How many elements a full block has room for after it has grown. A block of more than 64 KB gets 32 KB more. The runtime takes twice the
memory that it needs then, so that the block is not copied again until it has doubled, and memory that holds no elements is not touched. -/
def moreCap (α : Type) [Flat α] (b : ByteArray) : Nat :=
  if b.size = 8 then 4 else if b.size ≤ 65536 then 2 * cap α b else cap α b + (4096 / words α + 1)

/-- More room. What fills it is never read. For a small block another copy of the block is cheapest. -/
def grow (α : Type) [Flat α] (b : ByteArray) : ByteArray :=
  if b.size = 8 then b ++ Bytes.zeros (8 * (4 * words α))
  else if b.size ≤ 65536 then
    let copy := b.extract 8 b.size
    b ++ copy
  else Bytes.addZeros b (8 * ((4096 / words α + 1) * words α))

theorem grow_append {b : ByteArray} (h : WF α b) : ∃ c, grow α b = b ++ c ∧ b.size + c.size = 8 * (1 + moreCap α b * words α) := by
  have hz := h.size
  unfold grow moreCap
  split
  · exact ⟨_, rfl, by rw [Bytes.zeros_size]; omega⟩
  · split
    · exact ⟨b.extract 8 b.size, rfl, by rw [Nat.mul_assoc]; simp; omega⟩
    · obtain ⟨c, hc, hn⟩ := Bytes.addZeros_eq b (8 * ((4096 / words α + 1) * words α))
      exact ⟨c, hc, by rw [hn, Nat.add_mul (cap α b)]; omega⟩

theorem grow_size {b : ByteArray} (h : WF α b) : (grow α b).size = 8 * (1 + moreCap α b * words α) := by
  obtain ⟨c, hc, hs⟩ := grow_append h
  rw [hc, ByteArray.size_append, hs]

theorem grow_grown {b : ByteArray} (h : WF α b) (hf : (grow α b).size < USize.size) (he : count α b = cap α b) :
    Grown α b (grow α b) := by
  have hz := h.size
  have hw := words_pos (α := α)
  obtain ⟨c, hc, hcz⟩ := grow_append h
  have hsz := grow_size h
  have hcap := cap_of_size hsz
  have hgt : cap α b < cap α (grow α b) := by
    rw [hcap, moreCap]
    split
    · rename_i h8
      have : cap α b * words α = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with h | h <;> omega
    · rename_i h8
      have : cap α b ≠ 0 := fun h0 => by rw [h0] at hz; omega
      generalize 4096 / words α = m
      split <;> omega
  have h0 : W (grow α b) 0 = W b 0 := by rw [hc]; exact W_append_left (by omega)
  have hn : count α (grow α b) = count α b := by rw [count_eq hf, count_eq (Nat.lt_of_le_of_lt (by rw [hc, ByteArray.size_append]; omega) hf), h0]
  have ho : ∀ j < offset α (count α b), W (grow α b) j = W b j := fun j hj => by
    rw [hc]
    have := Nat.mul_le_mul_right (words α) h.le
    exact W_append_left (by unfold offset at hj; omega)
  exact ⟨⟨by rw [hcap]; exact hsz, by omega, fun h => absurd hf h,
    fun i hi => (h.clean i (hn ▸ hi)).congr fun k hk => ho _ (offset_lt (hn ▸ hi) hk).2⟩, hf, hn, by omega, ho⟩

/-- Adding an element by copying everything, for blocks that do not exist in memory. -/
def slowPush (b : ByteArray) (x : α) : ByteArray :=
  let n := count α b
  setW (writeAt x (b.extract 0 (8 * offset α n) ++ Bytes.zeros (8 * words α)) (offset α n)) 0
    (if 8 * (offset α n + words α) < USize.size then UInt64.ofNat (n + 1) else 0)

theorem slowPush_pushed {b : ByteArray} (h : WF α b) (x : α) : Pushed b x (slowPush b x) := by
  have hz := h.size
  have hw := words_pos (α := α)
  have hle : 8 * offset α (count α b) ≤ b.size := by
    rw [hz, offset]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.le) _)
  unfold slowPush
  dsimp only
  generalize hn : count α b = n at *
  have ho : 1 ≤ offset α n := Nat.le_add_right ..
  generalize hc : b.extract 0 (8 * offset α n) ++ Bytes.zeros (8 * words α) = c
  have hcz : c.size = 8 * (offset α n + words α) := by
    rw [← hc, ByteArray.size_append, ByteArray.size_extract, Bytes.zeros_size]; omega
  have hW : ∀ i, 8 * i + 8 ≤ 8 * offset α n → W c i = W b i := fun i hi => by
    rw [← hc, W_append_left (by rw [ByteArray.size_extract]; omega), W_extract hle hi]
  generalize hd : writeAt x c (offset α n) = d
  have hdz : d.size = c.size := by rw [← hd, size_writeAt]
  generalize hv : (if 8 * (offset α n + words α) < USize.size then UInt64.ofNat (n + 1) else 0) = v
  have hsz' : (setW d 0 v).size = 8 * (offset α n + words α) := by rw [size_setW, hdz, hcz]
  have hsz : (setW d 0 v).size = 8 * (1 + (n + 1) * words α) := by
    rw [hsz']
    unfold offset
    have := Nat.succ_mul n (words α)
    rw [Nat.succ_eq_add_one] at this
    omega
  have hcap := cap_of_size hsz
  have hWd := W_setW (b := d) (i := 0) v (by rw [hdz, hcz]; omega)
  have hcount : count α (setW d 0 v) = n + 1 := by
    unfold count
    rw [hsz', hcap]
    split
    · rename_i hf
      have h64 := USize.size_le_uint64Size
      have := Nat.le_mul_of_pos_right (n + 1) hw
      rw [hWd, ite_eq_left rfl, ← hv, ite_eq_left hf, UInt64.toNat_ofNat_of_lt' (by omega)]
    · rfl
  have h1 : ∀ i h, W (setW d 0 v) (offset α n + i) = word x i h := fun i hi => by
    rw [hWd, ite_eq_right (by omega), ← hd, W_writeAt (by omega), dite_eq_left (by omega)]; exact word_index (Nat.add_sub_cancel_left ..)
  have h2 : ∀ j, 1 ≤ j → j < offset α n → W (setW d 0 v) j = W b j := fun j h1 h2 => by
    rw [hWd, ite_eq_right (by omega), ← hd, W_writeAt (by omega), dite_eq_right (by omega), hW j (by omega)]
  subst hn
  exact ⟨⟨by rw [hcap]; exact hsz, by rw [hcount, hcap]; exact Nat.le_refl _,
    fun hf => by rw [hWd, ite_eq_left rfl, ← hv, ite_eq_right (hsz' ▸ hf)], by rw [hcount]; exact push_clean h h1 h2⟩, hcount, h1, h2⟩

/-- Store `x`, which has the words `g`, in a block that has room. -/
@[inline] def putU {b : ByteArray} (h : WF α b) (hf : b.size < USize.size) (n : USize) (hn : n.toNat = count α b)
    (hr : count α b < cap α b) (g : (i : Nat) → i < words α → UInt64) (x : α) (hg : g = wordOf x) : {b' : ByteArray // Pushed b x b'} :=
  have ho : (offU α n).toNat = offset α n.toNat := offU_toNat hf (by rw [hn]; exact h.slot_le hr)
  let c := writeWordsU g b (offU α n) hf (by rw [ho, hn]; exact h.slot_le hr)
  have hc : c = writeAt x b (offset α (count α b)) := by rw [← hn, ← ho]; exact writeWordsU_eq hg
  have hcz : c.size = b.size := by rw [hc, size_writeAt]
  ⟨setU c 0 (n.toUInt64 + 1) (by rw [hcz]; exact hf) (by have := h.size; rw [hcz]; simp; omega), by
    rw [setU_eq, hc]
    have e : n.toUInt64 + 1 = UInt64.ofNat (count α b + 1) := by
      rw [← hn]; apply UInt64.toNat_inj.mp; simp
    rw [e]; exact pushed h hr hf x⟩

theorem offU_count {b : ByteArray} (h : WF α b) (hf : b.size < USize.size) :
    (offU α (countU h)).toNat = 1 + count α b * words α := by
  have hz := h.size
  have hle := Nat.mul_le_mul_right (words α) h.le
  have h4 : ((countU h) * USize.ofNat (words α)).toNat = count α b * words α := by
    by_cases h0 : count α b = 0
    · rw [USize.toNat_mul, countU_toNat h hf, h0]; simp
    · have := Nat.le_mul_of_pos_left (words α) (Nat.pos_of_ne_zero h0)
      rw [USize.toNat_mul, countU_toNat h hf, USize.toNat_ofNat_of_lt' (by omega)]
      exact Nat.mod_eq_of_lt (show _ < USize.size by omega)
  rw [offU, USize.toNat_add, toNat_one, h4]
  exact Nat.mod_eq_of_lt (show _ < USize.size by omega)

/-- The test for room compares word offsets, so it needs no division. -/
theorem room_iff {b : ByteArray} (h : WF α b) (hf : b.size < USize.size) :
    offU α (countU h) < b.usize >>> 3 ↔ count α b < cap α b := by
  rw [USize.lt_iff_toNat_lt, shr3 hf, offU_count h hf, show b.size / 8 = 1 + cap α b * words α by rw [h.size]; omega,
    Nat.add_lt_add_iff_left, Nat.mul_lt_mul_right words_pos]

/-- Add an element to a full block. Whether a larger block can exist is asked first, so that nothing else holds the block
when it is copied into the larger one. -/
@[noinline, specialize] def growPush {b : ByteArray} (h : WF α b) (he : count α b = cap α b) (x : α) :
    {b' : ByteArray // Pushed b x b'} :=
  if hf : 8 * (1 + moreCap α b * words α) < USize.size then
    have hf : (grow α b).size < USize.size := by rw [grow_size h]; exact hf
    have g := grow_grown h hf he
    let ⟨c, hc⟩ := (⟨grow α b, rfl⟩ : {c : ByteArray // c = grow α b})
    have g : Grown α b c := hc ▸ g
    have hf : c.size < USize.size := hc ▸ hf
    let ⟨d, hd⟩ := putU g.wf hf (countU g.wf) (countU_toNat _ hf) (by rw [g.count]; exact g.room) (wordOf x) x rfl
    ⟨d, hd.wf, by rw [hd.count, g.count], by rw [← g.count]; exact hd.words,
      fun j h1 h2 => by rw [hd.old j h1 (by rw [g.count]; exact h2), g.old j h2]⟩
  else ⟨slowPush b x, slowPush_pushed h x⟩

@[inline] def pushU {b : ByteArray} (h : WF α b) (hf : b.size < USize.size) (g : (i : Nat) → i < words α → UInt64) (x : Unit → α)
    (hg : g = wordOf (x ())) : {b' : ByteArray // Pushed b (x ()) b'} :=
  if hr : offU α (countU h) < b.usize >>> 3 then putU h hf (countU h) (countU_toNat _ hf) ((room_iff h hf).mp hr) g (x ()) hg
  else
    let ⟨c, hc⟩ := growPush h (Nat.le_antisymm h.le (Nat.le_of_not_lt (mt (room_iff h hf).mpr hr))) (cold (x ()))
    ⟨c, cold_eq (x ()) ▸ hc⟩

/-- `push` for a block whose first word says 0. -/
@[noinline, specialize] def push0 {b : ByteArray} (h : WF α b) (x : α) : {b' : ByteArray // Pushed b x b'} :=
  if hf : Fits b then pushU h hf.lt (wordOf x) (fun _ => x) rfl else ⟨slowPush b x, slowPush_pushed h x⟩

/-- Add `x`, which has the words `g`. If the words are in memory already, `x` is made from them only in the rare cases. It is a function
for that reason. -/
@[inline] def push {b : ByteArray} (h : WF α b) (g : (i : Nat) → i < words α → UInt64) (x : Unit → α) (hg : g = wordOf (x ())) :
    {b' : ByteArray // Pushed b (x ()) b'} :=
  if hn : 0 < countU h then pushU h (lt_countU h hn).1 g x hg
  else
    let ⟨c, hc⟩ := push0 h (cold (x ()))
    ⟨c, cold_eq (x ()) ▸ hc⟩

end Flat.Buf

/-- An array of values that are stored directly. The interface follows `Array`. -/
structure FlatArray (α : Type) [Flat α] where
  /-- the number of elements, the elements, and spare room -/
  bytes : ByteArray
  wf : Buf.WF α bytes

namespace FlatArray

open Buf

variable {α : Type} [Flat α]

/-- The number of elements of an array whose first word says 0. -/
@[noinline] def zeroSize (a : @& FlatArray α) : Nat := if Fits a.bytes then 0 else cap α a.bytes

/-- The number of elements. -/
@[inline] def size (a : @& FlatArray α) : Nat := if 0 < countU a.wf then (countU a.wf).toNat else a.zeroSize

theorem size_eq {a : FlatArray α} : a.size = count α a.bytes := by
  unfold size
  split
  · rename_i h; exact countU_toNat _ (lt_countU a.wf h).1
  · rename_i h
    unfold zeroSize
    split
    · rename_i hf
      rw [USize.lt_iff_toNat_lt, countU_toNat _ hf.lt] at h
      exact (Nat.eq_zero_of_not_pos h).symm
    · rename_i hf
      have : ¬ a.bytes.size < USize.size := fun h => hf (USize.toNat_ofNat_of_lt' h)
      rw [count, ite_eq_right this]

@[inline] def isEmpty (a : @& FlatArray α) : Bool := a.size == 0

@[simp, grind =] theorem isEmpty_iff {a : FlatArray α} : a.isEmpty = true ↔ a.size = 0 := by simp [isEmpty]

theorem zeros_wf {n : Nat} (h : 8 * (1 + n * words α) < USize.size) :
    WF α (Bytes.zeros (8 * (1 + n * words α))) ∧ count α (Bytes.zeros (8 * (1 + n * words α))) = 0 := by
  have h1 := cap_of_size (α := α) (b := Bytes.zeros (8 * (1 + n * words α))) (Bytes.zeros_size _)
  have h2 : count α (Bytes.zeros (8 * (1 + n * words α))) = 0 := by rw [count_eq (by rw [Bytes.zeros_size]; exact h)]; simp
  exact ⟨⟨by rw [h1, Bytes.zeros_size], by omega, fun _ => W_zeros .., fun i hi => by omega⟩, h2⟩

theorem zero_wf : 8 * (1 + 0 * words α) < USize.size := by have := USize.le_size; omega

/-- No elements, and room for `n`. -/
def emptyWithCapacity (n : Nat) : FlatArray α :=
  if h : 8 * (1 + n * words α) < USize.size then ⟨Bytes.zeros (8 * (1 + n * words α)), (zeros_wf h).1⟩
  else ⟨Bytes.zeros (8 * (1 + 0 * words α)), (zeros_wf zero_wf).1⟩

theorem copies_wf {n : Nat} {x : α} (h : 8 * (1 + n * words α) < USize.size) (h0 : isZero x = true) :
    WF α (setW (Bytes.zeros (8 * (1 + n * words α))) 0 (UInt64.ofNat n)) ∧ count α (setW (Bytes.zeros (8 * (1 + n * words α))) 0 (UInt64.ofNat n)) = n := by
  have hz : (setW (Bytes.zeros (8 * (1 + n * words α))) 0 (UInt64.ofNat n)).size = 8 * (1 + n * words α) := by rw [size_setW, Bytes.zeros_size]
  have h1 := cap_of_size (α := α) hz
  have h2 : count α (setW (Bytes.zeros (8 * (1 + n * words α))) 0 (UInt64.ofNat n)) = n := by
    have := Nat.le_mul_of_pos_right n (words_pos (α := α))
    have := USize.size_le_uint64Size
    rw [count_eq (by rw [hz]; exact h), W_setW _ (by rw [Bytes.zeros_size]; omega), ite_eq_left rfl, UInt64.toNat_ofNat_of_lt' (by omega)]
  refine ⟨⟨by rw [h1, hz], by omega, fun hf => absurd (by rw [hz]; exact h) hf, fun i hi => cleanAt_of_words (x := x) fun k hk => ?_⟩, h2⟩
  rw [W_setW _ (by rw [Bytes.zeros_size]; omega), ite_eq_right (by unfold offset; omega), W_zeros, isZero_iff_word.mp h0 k hk]

@[inline] def empty : FlatArray α := emptyWithCapacity 0

instance : EmptyCollection (FlatArray α) := ⟨empty⟩
instance : Inhabited (FlatArray α) := ⟨empty⟩

@[simp, grind =] theorem empty_eq : (empty : FlatArray α) = ∅ := rfl

theorem size_emptyWithCapacity {n : Nat} : (emptyWithCapacity n : FlatArray α).size = 0 := by
  rw [size_eq]
  unfold emptyWithCapacity
  split
  · exact (zeros_wf ‹_›).2
  · exact (zeros_wf zero_wf).2

@[simp, grind =] theorem size_empty : (∅ : FlatArray α).size = 0 := size_emptyWithCapacity

theorem slot_le (a : FlatArray α) {i : Nat} (h : i < a.size) : 8 * (offset α i + words α) ≤ a.bytes.size :=
  a.wf.slot_le (Nat.lt_of_lt_of_le (by rw [← size_eq]; exact h) a.wf.le)

theorem size_lt (a : FlatArray α) (hf : a.bytes.size < USize.size) : a.size < USize.size := by
  rw [size_eq]; exact Nat.lt_of_le_of_lt a.wf.le (Nat.lt_trans a.wf.cap_lt hf)

/-- Element `i`, for a machine-word index into an array whose size is known to fit one. -/
@[inline] def uget (a : @& FlatArray α) (i : USize) (h : i.toNat < a.size) (hf : a.bytes.size < USize.size) : α :=
  readU α a.bytes (offU α i) hf (by rw [offU_toNat (α := α) hf (a.slot_le h)]; exact a.slot_le h)

/-- The words of `a.uget i`. -/
@[inline] def ugetWords (a : @& FlatArray α) (i : USize) (h : i.toNat < a.size) (hf : a.bytes.size < USize.size) : (k : Nat) → k < words α → UInt64 :=
  wordAt a.bytes a.wf hf i (by rw [← size_eq]; exact h)

theorem uget_eq {a : FlatArray α} {i : USize} {h hf} : a.uget i h hf = item α a.bytes i.toNat := by
  rw [uget, readU_eq, offU_toNat hf (a.slot_le h), item]

theorem ugetWords_eq {a : FlatArray α} {i : USize} {h hf} : a.ugetWords i h hf = wordOf (a.uget i h hf) := by rw [uget_eq]; exact wordAt_eq

/-- `i` is below the first word, so it is an index, and everything it needs fits a machine word. -/
theorem fits_of_lt {a : FlatArray α} {i : USize} (h : i < countU a.wf) : a.bytes.size < USize.size := (lt_countU a.wf h).1

theorem lt_size {a : FlatArray α} {i : USize} (h : i < countU a.wf) : i.toNat < a.size := by
  rw [size_eq]; exact (lt_countU a.wf h).2

theorem toNat_ofNat {a : FlatArray α} {i : Nat} (hf : a.bytes.size < USize.size) (h : i < a.size) : (USize.ofNat i).toNat = i :=
  USize.toNat_ofNat_of_lt' (Nat.lt_trans h (a.size_lt hf))

/-- Element `i`, after the comparison with the first word. -/
@[inline] def getU (a : @& FlatArray α) (i : USize) (h : i < countU a.wf) : α := a.uget i (lt_size h) (fits_of_lt h)

@[inline] def wordOr (a : @& FlatArray α) (i : USize) (c : Prop) [Decidable c] (h : c → i < countU a.wf) {ι : Type}
    (slow : FlatArray α → ι → α) (k : ι) (j : Nat) (hj : j < words α) : UInt64 :=
  if hc : c then
    have hf := fits_of_lt (h hc)
    have hs := a.slot_le (lt_size (h hc))
    have ho := offU_toNat hf hs
    Flat.getU a.bytes (offU α i + USize.ofNat j) hf (by rw [add_toNat (n := a.bytes.size) (by omega) (by omega)]; omega)
  else word (slow a k) j hj

/-- Element `i` if `c`, and otherwise `slow a k`. The choice is made word by word, so the compiler has no reason to make an object that holds
a record from either side. `slow` is a function without free variables: Lean makes an object for a `fun _ => …` that uses `a`, if the program has an `if` near it. -/
@[inline] def getOr (a : @& FlatArray α) (i : USize) (c : Prop) [Decidable c] (h : c → i < countU a.wf) {ι : Type}
    (slow : FlatArray α → ι → α) (k : ι) : α :=
  ofWords (a.wordOr i c h slow k)

theorem getOr_eq {a : FlatArray α} {i : USize} {c : Prop} [Decidable c] {h : c → i < countU a.wf} {ι : Type}
    {slow : FlatArray α → ι → α} {k : ι} : a.getOr i c h slow k = if hc : c then a.getU i (h hc) else slow a k := by
  unfold getOr wordOr
  by_cases hc : c
  · simp only [dite_eq_left hc]; rfl
  · simp only [dite_eq_right hc]; exact ofWords_word _

@[noinline] def itemSlow (a : @& FlatArray α) (i : Nat) : α := item α a.bytes i

@[inline] def get (a : @& FlatArray α) (i : Nat) (_h : i < a.size) : α :=
  a.getOr (USize.ofNat i) (USize.ofNat i < countU a.wf) id itemSlow i

theorem get_eq {a : FlatArray α} {i : Nat} (h : i < a.size) : a.get i h = item α a.bytes i := by
  rw [get, getOr_eq]
  split
  · rename_i hu; rw [getU, uget_eq, toNat_ofNat (fits_of_lt hu) h]
  · rfl

/-- What `a[i]!` is when `i` is out of range, or the block exists only in the logic. -/
@[noinline, specialize] def getSlow [Inhabited α] (a : @& FlatArray α) (i : Nat) : α := if h : i < a.size then a.get i h else default

@[inline] instance : GetElem (FlatArray α) Nat α fun a i => i < a.size := ⟨get⟩

theorem getElem_eq {a : FlatArray α} {i : Nat} (h : i < a.size) : a[i] = item α a.bytes i := get_eq h

theorem getU_eq {a : FlatArray α} {i : USize} (h : i < countU a.wf) : a.getU i h = item α a.bytes i.toNat := uget_eq

@[inline] instance : GetElem? (FlatArray α) Nat α fun a i => i < a.size where
  getElem? a i := if h : i < a.size then some (a.get i h) else none
  getElem! a i := a.getOr (USize.ofNat i) (USize.ofNat i < countU a.wf ∧ (USize.ofNat i).toNat = i) And.left getSlow i

instance : LawfulGetElem (FlatArray α) Nat α fun a i => i < a.size where
  getElem?_def a i inst := by cases inst <;> rename_i h <;> simp only [h, dite_true, dite_false] <;> (first | exact dite_eq_left h | exact dite_eq_right h)
  getElem!_def a i := by
    have h1 : a.getSlow i = match a[i]? with | some x => x | none => default := by
      show dite .. = _; split <;> rename_i h <;> simp only [getElem?, h, dite_true, dite_false]
    show a.getOr .. = _
    rw [getOr_eq]
    split
    · rename_i h
      refine Eq.trans ?_ h1
      rw [getSlow, dite_eq_left (h.2 ▸ lt_size h.1), get_eq, getU_eq, h.2]
    · exact h1

theorem wf_writeAt (a : FlatArray α) {i : Nat} (x : α) (h : i < a.size) : WF α (writeAt x a.bytes (offset α i)) ∧
    count α (writeAt x a.bytes (offset α i)) = count α a.bytes := by
  have hz : (writeAt x a.bytes (offset α i)).size = a.bytes.size := size_writeAt
  have hc := cap_congr (α := α) hz
  have h0 : W (writeAt x a.bytes (offset α i)) 0 = W a.bytes 0 := by
    rw [W_writeAt (a.slot_le h), dite_eq_right (by unfold offset; omega)]
  have hn : count α (writeAt x a.bytes (offset α i)) = count α a.bytes := by unfold count; rw [hc, h0, hz]
  refine ⟨⟨by rw [hz, hc]; exact a.wf.size, by rw [hn, hc]; exact a.wf.le, by rw [hz, h0]; exact a.wf.big, fun j hj => ?_⟩, hn⟩
  have hs := a.slot_le h
  by_cases e : j = i
  · subst e
    exact cleanAt_of_words (x := x) fun k hk => by rw [W_writeAt hs, dite_eq_left (by omega)]; exact word_index (Nat.add_sub_cancel_left ..)
  · exact (a.wf.clean j (hn ▸ hj)).congr fun k hk => by
      have := offset_disj (α := α) e
      rw [W_writeAt hs, dite_eq_right (by omega)]

/-- Replace element `i`, after the comparison with the first word. -/
@[inline] def setU (a : FlatArray α) (i : USize) (x : α) (h : i < countU a.wf) : FlatArray α :=
  have hf := fits_of_lt h
  have hs := a.slot_le (lt_size h)
  ⟨writeU x a.bytes (offU α i) hf (by rw [offU_toNat hf hs]; exact hs), by
    rw [writeU_eq, offU_toNat hf hs]; exact (a.wf_writeAt x (lt_size h)).1⟩

theorem bytes_setU {a : FlatArray α} {i : USize} {x : α} {h} : (a.setU i x h).bytes = writeAt x a.bytes (offset α i.toNat) := by
  simp only [setU, writeU_eq, offU_toNat (fits_of_lt h) (a.slot_le (lt_size h))]

/-- `set` for a block that exists only in the logic. -/
@[noinline, specialize] def setN (a : FlatArray α) (i : Nat) (x : α) (h : i < a.size) : FlatArray α :=
  ⟨writeAt x a.bytes (offset α i), (a.wf_writeAt x h).1⟩

/-- Replace element `i`. -/
@[inline] def set (a : FlatArray α) (i : Nat) (x : α) (h : i < a.size := by get_elem_tactic) : FlatArray α :=
  if hu : USize.ofNat i < countU a.wf then a.setU (USize.ofNat i) x hu else a.setN i (cold x) h

theorem bytes_set {a : FlatArray α} {i : Nat} {x : α} {h} : (a.set i x h).bytes = writeAt x a.bytes (offset α i) := by
  unfold set
  split
  · rename_i hu; rw [bytes_setU, toNat_ofNat (fits_of_lt hu) h]
  · rw [cold_eq, setN]

theorem setU_eq_set {a : FlatArray α} {i : USize} {x : α} {h} : a.setU i x h = a.set i.toNat x (lt_size h) := by
  have : (a.setU i x h).bytes = (a.set i.toNat x (lt_size h)).bytes := by rw [bytes_setU, bytes_set]
  generalize a.setU i x h = b at *; generalize a.set i.toNat x _ = c at *
  cases b; cases c; cases this; rfl

/-- What `a.set! i x` is when `i` is out of range, or the block exists only in the logic. -/
@[noinline, specialize] def setSlow (a : FlatArray α) (i : Nat) (x : α) : FlatArray α := if h : i < a.size then a.set i x h else a

/-- `set`, which does nothing when `i` is out of range. -/
@[inline] def set! (a : FlatArray α) (i : Nat) (x : α) : FlatArray α :=
  if h : USize.ofNat i < countU a.wf ∧ (USize.ofNat i).toNat = i then a.setU (USize.ofNat i) x h.1 else a.setSlow i (cold x)

theorem set!_eq {a : FlatArray α} {i : Nat} {x : α} : a.set! i x = if h : i < a.size then a.set i x h else a := by
  unfold set!
  split
  · rename_i h
    have hi : i < a.size := h.2 ▸ lt_size h.1
    rw [dite_eq_left hi, set, dite_eq_left h.1]
  · rw [cold_eq, setSlow]

/-! Indices that are machine words, as in `Array`. -/

@[inline] instance : GetElem (FlatArray α) USize α fun a i => i.toNat < a.size where
  getElem a i _ := a.getOr i (i < countU a.wf) id (fun a i => a.itemSlow i.toNat) i

theorem getElem_usize {a : FlatArray α} {i : USize} (h : i.toNat < a.size) : a[i] = a[i.toNat] := by
  show a.getOr .. = _
  rw [getElem_eq h, getOr_eq]
  split
  · exact uget_eq
  · rfl

@[inline] instance : GetElem? (FlatArray α) USize α fun a i => i.toNat < a.size where
  getElem? a i := if h : i.toNat < a.size then some a[i] else none
  getElem! a i := a.getOr i (i < countU a.wf) id (fun a i => a.getSlow i.toNat) i

theorem getElem!_usize [Inhabited α] {a : FlatArray α} {i : USize} : a[i]! = a[i.toNat]! := by
  show a.getOr .. = a.getOr ..
  rw [getOr_eq, getOr_eq]
  by_cases h : i < countU a.wf
  · rw [dite_eq_left h, dite_eq_left ⟨by simpa using h, by simp⟩]; congr 1; simp
  · rw [dite_eq_right h, dite_eq_right (by simpa using h)]

/-- `set!` for a machine-word index. -/
@[inline] def uset! (a : FlatArray α) (i : USize) (x : α) : FlatArray α :=
  if h : i < countU a.wf then a.setU i x h else a.setSlow i.toNat (cold x)

@[simp] theorem uset!_eq {a : FlatArray α} {i : USize} {x : α} : a.uset! i x = a.set! i.toNat x := by
  unfold uset!
  rw [set!_eq]
  split
  · rename_i h; rw [setU_eq_set, dite_eq_left (lt_size h)]
  · rw [cold_eq, setSlow]

/-- Add an element at the end. -/
@[inline] def push (a : FlatArray α) (x : α) : FlatArray α :=
  let ⟨_, h⟩ := a
  let r := Buf.push h (wordOf x) (fun _ => x) rfl
  ⟨r.1, r.2.wf⟩

/-- `push` for a value whose words are at hand. -/
@[inline] def pushWords (a : FlatArray α) (g : (i : Nat) → i < words α → UInt64) (x : Unit → α) (hg : g = wordOf (x ())) : FlatArray α :=
  let ⟨_, h⟩ := a
  let r := Buf.push h g x hg
  ⟨r.1, r.2.wf⟩

@[simp] theorem pushWords_eq {a : FlatArray α} {g : (i : Nat) → i < words α → UInt64} {x : Unit → α} {hg} : a.pushWords g x hg = a.push (x ()) := by subst hg; rfl

theorem pushed (a : FlatArray α) (x : α) : Pushed a.bytes x (a.push x).bytes := (Buf.push a.wf (wordOf x) (fun _ => x) rfl).2

theorem cleared (a : FlatArray α) (hf : a.bytes.size < USize.size) :
    WF α (setW a.bytes 0 0) ∧ count α (setW a.bytes 0 0) = 0 := by
  have h1 := cap_congr (α := α) (size_setW a.bytes 0 0)
  have h2 := a.wf.size
  have h3 : count α (setW a.bytes 0 0) = 0 := by
    rw [count_eq (by rw [size_setW]; exact hf), W_setW _ (by omega)]; rfl
  exact ⟨⟨by rw [size_setW, h1, h2], by omega, fun h => absurd (by rw [size_setW]; exact hf) h, fun i hi => by omega⟩, h3⟩

/-- No elements. The room stays, so filling it again allocates nothing. -/
@[inline] def clear (a : FlatArray α) : FlatArray α :=
  if hf : Fits a.bytes then
    ⟨Flat.setU a.bytes 0 0 hf.lt (by have := a.wf.size; simp; omega), by rw [setU_eq]; exact (a.cleared hf.lt).1⟩
  else empty

/-- The same array. When the program runs with `LEAN_ABORT_ON_NONLINEAR` set, it stops at the first copy of this array
that comes from a second reference, as with `Array.markLinear`. -/
@[never_extract, inline] def markLinear (a : FlatArray α) : FlatArray α := ⟨a.bytes.markLinear, a.wf⟩

@[simp, grind =] theorem markLinear_eq {a : FlatArray α} : a.markLinear = a := rfl

/-! ## What the operations do

The names are those of `Array`. `toArray` gives the same elements in an ordinary array. -/

@[simp] theorem size_set {a : FlatArray α} {i : Nat} {x : α} {h} : (a.set i x h).size = a.size := by
  rw [size_eq, size_eq, bytes_set]; exact (a.wf_writeAt x h).2

@[simp, grind =] theorem size_push {a : FlatArray α} {x : α} : (a.push x).size = a.size + 1 := by
  rw [size_eq, size_eq]; exact (a.pushed x).count

theorem getElem_push {a : FlatArray α} {x : α} {i : Nat} (h : i < (a.push x).size) :
    (a.push x)[i] = if h' : i < a.size then a[i] else x := by
  rw [size_push] at h
  rw [getElem_eq]
  split
  · rename_i h'; rw [getElem_eq]; exact (a.pushed x).rest i (by rw [← size_eq]; exact h')
  · rw [show i = count α a.bytes by rw [← size_eq]; omega]; exact (a.pushed x).last

theorem getElem_set {a : FlatArray α} {x : α} {i j : Nat} {h : i < a.size} (h' : j < (a.set i x h).size) :
    (a.set i x h)[j] = if i = j then x else a[j]'(by simpa using h') := by
  rw [getElem_eq, bytes_set, getElem_eq]
  split
  · rename_i e; subst e; exact readAt_writeAt (a.slot_le h)
  · rename_i e; exact readAt_writeAt_of_disjoint (α := α) (a.slot_le h) (offset_disj (α := α) (Ne.symm e))

def toArray (a : FlatArray α) : Array α := Array.ofFn fun i : Fin a.size => a[i]

@[simp, grind =] theorem size_toArray {a : FlatArray α} : a.toArray.size = a.size := by simp [toArray]

@[simp] theorem getElem_toArray {a : FlatArray α} {i : Nat} (h : i < a.toArray.size) :
    a.toArray[i] = a[i]'(by simpa using h) := by simp [toArray]

@[simp] theorem getElem!_toArray [Inhabited α] {a : FlatArray α} {i : Nat} : a.toArray[i]! = a[i]! := by
  by_cases h : i < a.size
  · rw [getElem!_pos a.toArray i (by simpa using h), getElem!_pos a i h, getElem_toArray]
  · rw [getElem!_neg a.toArray i (by simpa using h), getElem!_neg a i h]

@[simp, grind =] theorem toArray_empty : (∅ : FlatArray α).toArray = #[] := by
  apply Array.eq_empty_of_size_eq_zero; simp

@[simp] theorem toArray_emptyWithCapacity {n : Nat} : (emptyWithCapacity n : FlatArray α).toArray = #[] := by
  apply Array.eq_empty_of_size_eq_zero; simp [size_emptyWithCapacity]

@[simp, grind =] theorem size_clear {a : FlatArray α} : a.clear.size = 0 := by
  unfold clear
  split
  · rename_i hf; rw [size_eq]; simp only [setU_eq]; exact (a.cleared hf.lt).2
  · exact size_emptyWithCapacity

@[simp, grind =] theorem toArray_clear {a : FlatArray α} : a.clear.toArray = #[] := by
  apply Array.eq_empty_of_size_eq_zero; simp

@[simp, grind =] theorem toArray_push {a : FlatArray α} {x : α} : (a.push x).toArray = a.toArray.push x := by
  apply Array.ext
  · simp
  · intro i h1 h2; simp [getElem_push, Array.getElem_push]

/-- `n` copies of an `x` that is all zero: one block of zeros. -/
def zeros (n : Nat) (x : α) (h : isZero x = true ∧ 8 * (1 + n * words α) < USize.size) : FlatArray α :=
  ⟨setW (Bytes.zeros (8 * (1 + n * words α))) 0 (UInt64.ofNat n), (copies_wf h.2 h.1).1⟩

theorem toArray_zeros {n : Nat} {x : α} {h} : (zeros n x h).toArray = Array.replicate n x := by
  have hw := isZero_iff_word.mp h.1
  have hs : (zeros n x h).size = n := size_eq.trans (copies_wf h.2 h.1).2
  apply Array.ext
  · rw [size_toArray, hs, Array.size_replicate]
  · intro i h1 h2
    rw [getElem_toArray, Array.getElem_replicate, getElem_eq]
    refine Eq.trans (congrArg ofWords ?_) (ofWords_word x)
    funext k hk
    rw [hw k hk]
    show W (setW (Bytes.zeros (8 * (1 + n * words α))) 0 _) _ = 0
    rw [W_setW _ (by rw [Bytes.zeros_size]; omega), ite_eq_right (by unfold offset; omega), W_zeros]

/-- `n` copies of `x`. If `x` is all zero, as `0` and `false` are, this takes no loop. -/
@[inline] def replicate (n : Nat) (x : α) : FlatArray α :=
  if h : isZero x = true ∧ 8 * (1 + n * words α) < USize.size then zeros n x h else Nat.fold n (fun _ _ a => a.push x) (emptyWithCapacity n)

@[simp] theorem toArray_replicate {n : Nat} {x : α} : (replicate n x).toArray = Array.replicate n x := by
  have : ∀ (k : Nat) (a : FlatArray α), (Nat.fold k (fun _ _ a => a.push x) a).toArray = a.toArray ++ Array.replicate k x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro a; rw [Nat.fold_succ, toArray_push, ih, Array.replicate_succ, Array.append_push]
  unfold replicate
  split
  · exact toArray_zeros
  · rw [this]; simp

@[simp] theorem size_replicate {n : Nat} {x : α} : (replicate n x).size = n := by
  rw [← size_toArray, toArray_replicate, Array.size_replicate]

@[simp] theorem toArray_set {a : FlatArray α} {i : Nat} {x : α} {h : i < a.size} :
    (a.set i x h).toArray = a.toArray.set i x (by simpa using h) := by
  apply Array.ext
  · simp
  · intro j h1 h2; simp [getElem_set, Array.getElem_set]

@[simp] theorem toArray_set! {a : FlatArray α} {i : Nat} {x : α} : (a.set! i x).toArray = a.toArray.set! i x := by
  rw [set!_eq]
  split
  · rename_i h; simp [Array.set!, Array.setIfInBounds, h]
  · rename_i h; simp [Array.set!, Array.setIfInBounds, h]

instance : Membership α (FlatArray α) := ⟨fun a x => x ∈ a.toArray⟩

theorem mem_def {a : FlatArray α} {x : α} : x ∈ a ↔ x ∈ a.toArray := Iff.rfl

@[simp, grind =] theorem mem_push {a : FlatArray α} {x y : α} : y ∈ a.push x ↔ y ∈ a ∨ y = x := by simp [mem_def]

@[simp, grind .] theorem not_mem_empty {x : α} : ¬ x ∈ (∅ : FlatArray α) := by simp [mem_def]

@[grind →] theorem size_pos_of_mem {a : FlatArray α} {x : α} (h : x ∈ a) : 0 < a.size := by
  rw [← size_toArray]; exact Array.size_pos_of_mem h

@[simp, grind .] theorem not_mem_clear {a : FlatArray α} {x : α} : ¬ x ∈ a.clear := by simp [mem_def]

/-! ## Loops -/

theorem succ_toNat {i n : USize} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have := USize.lt_iff_toNat_lt.mp h
  rw [USize.toNat_add, toNat_one]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this (USize.toNat_lt_size n))

@[specialize] def forInU {m : Type → Type} {β : Type} [Monad m] (a : @& FlatArray α) (f : α → β → m (ForInStep β))
    (hf : a.bytes.size < USize.size) (n : USize) (hn : n.toNat = a.size) (i : USize) (b : β) : m β :=
  if h : i < n then do
    match ← f (a.uget i (hn ▸ USize.lt_iff_toNat_lt.mp h) hf) b with
    | .done b => pure b
    | .yield b => forInU a f hf n hn (i + 1) b
  else pure b
termination_by n.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h
  rw [succ_toNat h]; omega

@[inline] protected def forIn {m : Type → Type} {β : Type} [Monad m] (a : @& FlatArray α) (b : β)
    (f : α → β → m (ForInStep β)) : m β :=
  if hf : Fits a.bytes then forInU a f hf.lt (countU a.wf) (by rw [countU_toNat _ hf.lt, size_eq]) 0 b
  else ForIn.forIn a.toArray b f

@[inline] instance {m : Type → Type} [Monad m] : ForIn m (FlatArray α) α := ⟨fun a b f => a.forIn b f⟩

theorem forInU_eq {m : Type → Type} {β : Type} [Monad m] {a : FlatArray α} {f : α → β → m (ForInStep β)}
    {hf} {n : USize} {hn} (i : USize) (b : β) :
    a.forInU f hf n hn i b = ForIn.forIn (a.toArray.toList.drop i.toNat) b f := by
  fun_induction forInU a f hf n hn i b with
  | case1 i b h ih =>
    have hi : i.toNat < a.toArray.toList.length := by simpa [← hn] using USize.lt_iff_toNat_lt.mp h
    rw [List.drop_eq_getElem_cons hi, List.forIn_cons]
    congr 1
    · simp [uget_eq, getElem_eq]
    · funext r
      cases r with
      | done b => rfl
      | yield b => simp only [ih, succ_toNat h]
  | case2 i b h =>
    have : a.toArray.toList.length ≤ i.toNat := by simpa [← hn, USize.lt_iff_toNat_lt] using h
    rw [List.drop_eq_nil_of_le this, List.forIn_nil]

/-- `for x in a` visits the elements in order. -/
theorem forIn_eq_forIn_toArray {m : Type → Type} {β : Type} [Monad m] {a : FlatArray α} {f : α → β → m (ForInStep β)}
    {b : β} : ForIn.forIn a b f = ForIn.forIn a.toArray b f := by
  show a.forIn b f = _
  unfold FlatArray.forIn
  split
  · rw [forInU_eq]; simp
  · rfl

end FlatArray
