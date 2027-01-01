module

public import Flat.Bytes

@[expose] public section

/-! # An array of 64-bit words, stored in a `ByteArray` -/

namespace Flat.Bytes

open ByteArray

/-- `2 ^ k` zero bytes. -/
def zeroBlock : Nat → ByteArray
  | 0 => ByteArray.empty.push 0
  | k + 1 => let a := zeroBlock k; a ++ a

/-- 32 KB of zeros, made once. -/
@[irreducible] def zeroPage : ByteArray := zeroBlock 15

/-- `n` more zero bytes, copied from `zeroPage`. -/
def addZeros (b : ByteArray) (n : Nat) : ByteArray :=
  if n ≤ 32768 then zeroPage.copySlice 0 b b.size n false else addZeros (zeroPage.copySlice 0 b b.size 32768 false) (n - 32768)
termination_by n
decreasing_by omega

/-- `n` zero bytes. -/
def zeros (n : Nat) : ByteArray := addZeros (ByteArray.emptyWithCapacity n) n

theorem get!_push (a : ByteArray) (v : UInt8) (i : Nat) :
    (a.push v).get! i = if i = a.size then v else a.get! i := by
  simp only [get!_eq, getElem!_push]

theorem get!_oob (t : ByteArray) (i : Nat) (h : t.size ≤ i) : t.get! i = 0 := by
  rw [get!_eq, getElem!_neg t i (by omega)]; rfl

theorem size_zeroBlock (k : Nat) : (zeroBlock k).size = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zeroBlock, ByteArray.size_append, ih, Nat.pow_succ]; omega

theorem get!_zeroBlock (k i : Nat) : (zeroBlock k).get! i = 0 := by
  induction k generalizing i with
  | zero => rw [zeroBlock, get!_push]; split <;> first | rfl | exact get!_oob _ _ (Nat.zero_le _)
  | succ k ih => rw [zeroBlock, get!_append]; split <;> exact ih _

theorem copySlice_end {a b : ByteArray} {n : Nat} {e : Bool} (_ : n ≤ a.size) : a.copySlice 0 b b.size n e = b ++ a.extract 0 n := by
  rw [ByteArray.copySlice_eq_append]
  simp [ByteArray.extract_eq_empty_iff.mpr]

theorem size_zeroPage : zeroPage.size = 32768 := by unfold zeroPage; rw [size_zeroBlock]

theorem size_addZeros (b : ByteArray) (n : Nat) : (addZeros b n).size = b.size + n := by
  have hz := size_zeroPage
  fun_induction addZeros b n with
  | case1 b n => rw [copySlice_end (by omega), ByteArray.size_append, ByteArray.size_extract]; omega
  | case2 b n _ ih => rw [ih, copySlice_end (by omega), ByteArray.size_append, ByteArray.size_extract]; omega

theorem get!_extract {b : ByteArray} {s t i : Nat} (ht : t ≤ b.size) : (b.extract s t).get! i = if s + i < t then b.get! (s + i) else 0 := by
  split
  · rw [get!_eq, get!_eq, getElem!_pos _ i (by rw [ByteArray.size_extract]; omega), getElem!_pos _ (s + i) (by omega), ByteArray.getElem_extract]
  · exact get!_oob _ _ (by rw [ByteArray.size_extract]; omega)

theorem addZeros_eq (b : ByteArray) (n : Nat) : ∃ c, addZeros b n = b ++ c ∧ c.size = n := by
  have hz := size_zeroPage
  fun_induction addZeros b n with
  | case1 b n h => exact ⟨_, copySlice_end (by omega), by rw [ByteArray.size_extract]; omega⟩
  | case2 b n h ih =>
    obtain ⟨c, hc, hn⟩ := ih
    exact ⟨zeroPage.extract 0 32768 ++ c, by rw [hc, copySlice_end (by omega), ByteArray.append_assoc],
      by rw [ByteArray.size_append, ByteArray.size_extract, hn]; omega⟩

theorem get!_addZeros {b : ByteArray} {n : Nat} (hb : ∀ i, b.get! i = 0) (i : Nat) : (addZeros b n).get! i = 0 := by
  have hz := size_zeroPage
  have one (b : ByteArray) (n : Nat) (h : n ≤ 32768) (hb : ∀ i, b.get! i = 0) (i : Nat) : (zeroPage.copySlice 0 b b.size n false).get! i = 0 := by
    rw [copySlice_end (by omega), get!_append, get!_extract (by omega), hb, show zeroPage.get! _ = 0 by unfold zeroPage; exact get!_zeroBlock ..]
    simp
  fun_induction addZeros b n with
  | case1 b n h => exact one b n h hb i
  | case2 b n _ ih => exact ih (one b _ (Nat.le_refl _) hb)

theorem zeros_size (n : Nat) : (zeros n).size = n := by
  rw [zeros, size_addZeros]; exact Nat.zero_add n

theorem zeros_get (n i : Nat) : (zeros n).get! i = 0 :=
  get!_addZeros (fun _ => get!_oob _ _ (Nat.zero_le _)) i

end Flat.Bytes

namespace Flat

open Bytes

/-! ## Word indices

`W b i` is the `i`-th 64-bit word of `b`. The compiled code indexes with `USize`. That is right as long as the
number of bytes fits a `USize`. It always does in memory, but Lean's logic has no such theorem, so each operation
asks (`Fits`), which the C compiler turns into a comparison or nothing, and has a slow path for the answer no. -/

/-- The `i`-th word. -/
def W (b : ByteArray) (i : Nat) : UInt64 := rd b (8 * i)

/-- Set the `i`-th word. -/
def setW (b : ByteArray) (i : Nat) (w : UInt64) : ByteArray := wr b (8 * i) w

/-- The size of `b` is a `USize`. -/
@[inline] def Fits (b : ByteArray) : Prop := b.usize.toNat = b.size

@[inline] instance (b : ByteArray) : Decidable (Fits b) := inferInstanceAs (Decidable (_ = _))

theorem Fits.lt {b : ByteArray} (h : Fits b) : b.size < USize.size := by
  rw [← h]; exact USize.toNat_lt_size _

theorem Fits.of_lt {b : ByteArray} (h : b.size < USize.size) : Fits b := USize.toNat_ofNat_of_lt' h

theorem Fits.of_size {b c : ByteArray} (h : Fits b) (e : c.size = b.size) : Fits c := by
  simpa [Fits, ByteArray.usize, e] using h

theorem shl3 {i : USize} (h : 8 * i.toNat < USize.size) : (i <<< 3).toNat = 8 * i.toNat := by
  rw [Nat.mul_comm] at h ⊢
  have hs : USize.size = 2 ^ System.Platform.numBits := rfl
  have h32 := System.Platform.le_numBits
  simp only [USize.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h3 : (3 : USize).toNat = 3 :=
    USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)
  rw [h3, Nat.mod_eq_of_lt (by omega : 3 < System.Platform.numBits)]
  exact Nat.mod_eq_of_lt (by omega)

@[inline] def getU (b : @& ByteArray) (i : USize) (hf : b.size < USize.size) (h : 8 * i.toNat + 8 ≤ b.size) : UInt64 :=
  b.ugetUInt64LE (i <<< 3) (by rw [shl3 (by omega)]; exact h)

@[inline] def setU (b : ByteArray) (i : USize) (w : UInt64) (hf : b.size < USize.size) (h : 8 * i.toNat + 8 ≤ b.size) :
    ByteArray :=
  b.usetUInt64LE (i <<< 3) w (by rw [shl3 (by omega)]; exact h)

theorem getU_eq {b : ByteArray} {i : USize} {hf h} : getU b i hf h = W b i.toNat := by
  unfold getU W
  rw [ugetUInt64LE_eq_rd, shl3 (by omega)]

theorem setU_eq {b : ByteArray} {i : USize} {w : UInt64} {hf h} : setU b i w hf h = setW b i.toNat w := by
  unfold setU setW
  rw [usetUInt64LE_eq_wr, shl3 (by omega)]

@[simp] theorem size_setW (b : ByteArray) (i : Nat) (w : UInt64) : (setW b i w).size = b.size := size_wr ..

theorem W_setW {b : ByteArray} {i : Nat} (w : UInt64) (h : 8 * i + 8 ≤ b.size) (j : Nat) :
    W (setW b i w) j = if j = i then w else W b j := by
  unfold W setW
  split
  · rename_i e; subst e; exact rd_wr_same _ _ _ h
  · exact rd_congr _ _ _ fun k h1 h2 => get!_wr_out _ _ _ h _ (by omega)

@[simp] theorem W_zeros (n i : Nat) : W (zeros n) i = 0 := by
  simp [W, rd, zeros_get]

theorem W_append_left {a b : ByteArray} {i : Nat} (h : 8 * i + 8 ≤ a.size) : W (a ++ b) i = W a i :=
  rd_congr _ _ _ fun k h1 h2 => by rw [get!_append, ite_eq_left (by omega)]

/-- Two arrays of whole words are equal when their words are. -/
theorem ext_W {a b : ByteArray} {n : Nat} (ha : a.size = 8 * n) (hb : b.size = 8 * n)
    (h : ∀ i < n, W a i = W b i) : a = b := by
  have key : ∀ (c : ByteArray) (i k : Nat), k < 8 → c.get! (8 * i + k) = (W c i >>> (8 * UInt64.ofNat k)).toUInt8 := by
    intro c i k hk
    refine UInt8.toNat_inj.mp (Nat.eq_of_testBit_eq fun b => ?_)
    have hc : ∀ (x : UInt8) n, 8 ≤ n → x.toNat.testBit n = false := fun x n h =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) h))
    simp only [W, rd, UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight]
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      rcases Nat.lt_or_ge b 8 with hb | hb
      · simp only [UInt64.reduceOfNat, UInt64.reduceMul, UInt64.toNat_ofNat, Nat.add_zero]
        simp (disch := omega) only [hc, decide_eq_true, decide_eq_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Nat.add_sub_cancel_left]
        try (congr 1; try omega)
      · simp [hc _ _ hb, Nat.not_lt.mpr hb]
  apply ByteArray.ext_getElem (by omega)
  intro j h1 h2
  have := key a (j / 8) (j % 8) (by omega)
  have h' := key b (j / 8) (j % 8) (by omega)
  rw [Nat.div_add_mod] at this h'
  rw [← getElem!_pos a j h1, ← getElem!_pos b j h2, ← get!_eq, ← get!_eq, this, h', h _ (by omega)]

end Flat
