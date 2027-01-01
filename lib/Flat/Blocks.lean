module

public import Flat.Array

@[expose] public section

/-! # Copying a run of elements at once

`extract` and `++` copy a run of elements as one block of memory (`ByteArray.copySlice`, which is `memmove`), and not element by element. -/

namespace Flat

open Bytes

theorem size_copySlice {src dst : ByteArray} {s d n : Nat} {e : Bool} (hs : s + n ≤ src.size) (hd : d ≤ dst.size) :
    (src.copySlice s dst d n e).size = max dst.size (d + n) := by
  rw [ByteArray.copySlice_eq_append]
  simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_data]; omega

theorem get!_copySlice {src dst : ByteArray} {s d n i : Nat} {e : Bool} (hs : s + n ≤ src.size) (hd : d ≤ dst.size) :
    (src.copySlice s dst d n e).get! i = if d ≤ i ∧ i < d + n then src.get! (s + (i - d)) else dst.get! i := by
  have h1 : (dst.extract 0 d).size = d := by rw [ByteArray.size_extract]; omega
  have h2 : (src.extract s (s + n)).size = n := by rw [ByteArray.size_extract]; omega
  rw [ByteArray.copySlice_eq_append, get!_append, get!_append, ByteArray.size_append, h1, h2, ByteArray.size_data, ByteArray.size_data,
    show min n (src.size - s) = n by omega, get!_extract hd, get!_extract hs, get!_extract (Nat.le_refl _)]
  by_cases h3 : i < d
  · rw [ite_eq_left (by omega), ite_eq_left h3, ite_eq_left (by omega), ite_eq_right (by omega), Nat.zero_add]
  · by_cases h4 : i < d + n
    · rw [ite_eq_left h4, ite_eq_right h3, ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right h4, ite_eq_right (by omega : ¬(d ≤ i ∧ i < d + n)), show d + n + (i - (d + n)) = i by omega]
      split
      · rfl
      · exact (get!_oob _ _ (by omega)).symm

/-- The words after copying `n` of them, from word `s` of `src` to word `d` of `dst`. -/
theorem W_copySlice {src dst : ByteArray} {s d n i : Nat} {e : Bool} (hs : 8 * (s + n) ≤ src.size) (hd : 8 * d ≤ dst.size) :
    W (src.copySlice (8 * s) dst (8 * d) (8 * n) e) i = if d ≤ i ∧ i < d + n then W src (s + (i - d)) else W dst i := by
  have g {j : Nat} := get!_copySlice (src := src) (dst := dst) (s := 8 * s) (d := 8 * d) (n := 8 * n) (i := j) (e := e) (by omega) hd
  split
  · unfold W rd
    simp only [g]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [show ∀ k, 8 * s + (8 * i + k - 8 * d) = 8 * (s + (i - d)) + k by omega, show 8 * s + (8 * i - 8 * d) = 8 * (s + (i - d)) by omega]
  · exact rd_congr _ _ _ fun j h1 h2 => by rw [g, ite_eq_right (by omega)]

end Flat

namespace FlatArray

open Flat Buf

variable {α : Type} [Flat α]

/-- The words of `n` elements. -/
def span (α : Type) [Flat α] (n : Nat) : Nat := n * words α

theorem offset_add {i j : Nat} : offset α (i + j) = offset α i + span α j := by rw [offset, offset, span, Nat.add_mul]; omega

theorem offset_zero_add {i : Nat} : offset α i = 1 + span α i := rfl

theorem span_le {i n : Nat} (h : i < n) : span α i + words α ≤ span α n := by
  have := Nat.mul_le_mul_right (words α) (show i + 1 ≤ n from h)
  rwa [Nat.succ_mul] at this

theorem toNat_count {n : Nat} (h : n < USize.size) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by have := USize.size_le_uint64Size; omega)

theorem toArray_eq {a : FlatArray α} {xs : Array α} (hn : count α a.bytes = xs.size) (h : ∀ i (hi : i < xs.size), item α a.bytes i = xs[i]) :
    a.toArray = xs := by
  apply Array.ext
  · rw [size_toArray, size_eq, hn]
  · intro i h1 h2; rw [getElem_toArray, getElem_eq, h i h2]

theorem item_eq {a : FlatArray α} {i : Nat} (h : i < a.size) : item α a.bytes i = a.toArray[i]'(by rwa [size_toArray]) := by
  rw [getElem_toArray, getElem_eq h]

/-- `n` elements of `a` from number `s` on, as a block with no spare room. -/
def sliceBytes (a : @& FlatArray α) (s n : Nat) : ByteArray :=
  a.bytes.copySlice (8 * offset α s) (setW (Bytes.zeros 8) 0 (UInt64.ofNat n)) (8 * 1) (8 * span α n)

theorem slice_ok {a : FlatArray α} {s n : Nat} (hf : a.bytes.size < USize.size) (h : s + n ≤ a.size) :
    WF α (a.sliceBytes s n) ∧ count α (a.sliceBytes s n) = n ∧ ∀ i < n, item α (a.sliceBytes s n) i = item α a.bytes (s + i) := by
  have hs : 8 * (offset α s + span α n) ≤ a.bytes.size := by
    rw [← offset_add, a.wf.size]
    have : s + n ≤ cap α a.bytes := Nat.le_trans h (by rw [size_eq]; exact a.wf.le)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _)
  have h8 : (setW (Bytes.zeros 8) 0 (UInt64.ofNat n)).size = 8 := by rw [size_setW, Bytes.zeros_size]
  have hz : (a.sliceBytes s n).size = 8 * (1 + n * words α) := by
    rw [sliceBytes, size_copySlice (by omega) (by omega), h8, span]; omega
  have hW {i : Nat} : W (a.sliceBytes s n) i = _ := W_copySlice hs (by omega)
  have hc := cap_of_size hz
  have hl : (a.sliceBytes s n).size < USize.size := by rw [hz]; unfold span offset at hs; omega
  have hn : count α (a.sliceBytes s n) = n := by
    rw [count_eq hl, hW, ite_eq_right (by omega), W_setW _ (by rw [Bytes.zeros_size]; decide), ite_eq_left rfl,
      toNat_count (Nat.lt_of_le_of_lt (by omega) (a.size_lt hf))]
  have ho {i : Nat} (hi : i < n) : ∀ j < words α, W (a.sliceBytes s n) (offset α i + j) = W a.bytes (offset α (s + i) + j) := fun j hj => by
    have := span_le (α := α) hi
    rw [hW, ite_eq_left (by rw [offset_zero_add]; omega), offset_add, offset_zero_add (i := i), show offset α s + (1 + span α i + j - 1) = offset α s + span α i + j by omega]
  exact ⟨⟨by rw [hc, hz], by omega, fun h => absurd hl h, fun i h => (a.wf.clean (s + i) (by rw [← size_eq]; omega)).congr (ho (hn ▸ h))⟩, hn,
    fun i h => readAt_congr (ho h)⟩

/-- `b` after `a`, in the block of `a`. -/
def blitBytes (a : FlatArray α) (b : @& FlatArray α) : ByteArray :=
  let n := a.size
  let m := b.size
  setW (b.bytes.copySlice (8 * 1) a.bytes (8 * offset α n) (8 * span α m)) 0 (UInt64.ofNat (n + m))

theorem blit_ok {a b : FlatArray α} (hf : a.bytes.size < USize.size) (h : a.size + b.size ≤ cap α a.bytes) :
    WF α (a.blitBytes b) ∧ count α (a.blitBytes b) = a.size + b.size ∧ (∀ i < a.size, item α (a.blitBytes b) i = item α a.bytes i) ∧
      ∀ i < b.size, item α (a.blitBytes b) (a.size + i) = item α b.bytes i := by
  have ha : 8 * (offset α a.size + span α b.size) ≤ a.bytes.size := by
    rw [← offset_add, a.wf.size]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  have hb : 8 * (1 + span α b.size) ≤ b.bytes.size := by
    rw [b.wf.size]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by rw [size_eq]; exact b.wf.le)) _)
  have h0 : 0 < offset α a.size := by unfold offset; omega
  have hz' : (b.bytes.copySlice (8 * 1) a.bytes (8 * offset α a.size) (8 * span α b.size)).size = a.bytes.size := by
    rw [size_copySlice (by omega) (by omega)]; omega
  have hz : (a.blitBytes b).size = a.bytes.size := by rw [blitBytes, size_setW, hz']
  have hW {i : Nat} : W (a.blitBytes b) i = if i = 0 then UInt64.ofNat (a.size + b.size) else
      if offset α a.size ≤ i ∧ i < offset α a.size + span α b.size then W b.bytes (1 + (i - offset α a.size)) else W a.bytes i := by
    rw [blitBytes, W_setW _ (by rw [hz']; omega), W_copySlice hb (by omega)]
  have hc := cap_congr (α := α) hz
  have hl : (a.blitBytes b).size < USize.size := by rw [hz]; exact hf
  have hn : count α (a.blitBytes b) = a.size + b.size := by
    rw [count_eq hl, hW, ite_eq_left rfl, toNat_count (Nat.lt_of_le_of_lt h (Nat.lt_trans a.wf.cap_lt hf))]
  have h1 {i : Nat} (hi : i < a.size) : ∀ j < words α, W (a.blitBytes b) (offset α i + j) = W a.bytes (offset α i + j) := fun j hj => by
    have := span_le (α := α) hi
    rw [hW, ite_eq_right (by unfold offset; omega), ite_eq_right (by simp only [offset_zero_add]; omega)]
  have h2 {i : Nat} (hi : i < b.size) : ∀ j < words α, W (a.blitBytes b) (offset α (a.size + i) + j) = W b.bytes (offset α i + j) := fun j hj => by
    have := span_le (α := α) hi
    rw [hW, ite_eq_right (by unfold offset; omega), offset_add, ite_eq_left (by omega), offset_zero_add (i := i),
      show 1 + (offset α a.size + span α i + j - offset α a.size) = 1 + span α i + j by omega]
  refine ⟨⟨by rw [hc, hz]; exact a.wf.size, by omega, fun h => absurd hl h, fun i hi => ?_⟩, hn, fun i hi => readAt_congr (h1 hi), fun i hi => readAt_congr (h2 hi)⟩
  by_cases e : i < a.size
  · exact (a.wf.clean i (by rw [← size_eq]; exact e)).congr (h1 e)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    have hk : k < b.size := by omega
    exact (b.wf.clean k (by rw [← size_eq]; exact hk)).congr (h2 hk)

end FlatArray
