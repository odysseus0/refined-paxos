module

import all Init.Data.Nat.Fold
public import Flat.Words
public import Bits

@[expose] public section

/-! # Values stored directly in arrays

`Flat α` says how a value of `α` is written as a fixed number of 64-bit words. `FlatArray` and `FlatSet` store the
words, so a record in them is not a heap object. `deriving Flat` writes the instance for a structure. -/

/-- `α` is a fixed number of 64-bit words. `ofWords_word` is the law that makes storing safe. -/
class Flat (α : Type) where
  /-- how many words -/
  words : Nat
  words_pos : 0 < words
  /-- the `i`-th word of a value -/
  word : α → (i : Nat) → i < words → UInt64
  /-- the value with these words -/
  ofWords : ((i : Nat) → i < words → UInt64) → α
  /-- a loop over the word indices, written out by the instance so that the compiler has nothing to loop over -/
  loop {β : Type} : ((i : Nat) → i < words → β → β) → β → β
  ofWords_word : ∀ x, ofWords (word x) = x
  loop_eq : ∀ {β : Type} (f : (i : Nat) → i < words → β → β) (b : β), loop f b = Nat.fold words f b

namespace Flat

@[inline] instance (priority := low) instOfBits [Bits α] : Flat α where
  words := 1
  words_pos := by decide
  word x _ _ := Bits.toWord x
  ofWords f := Bits.ofWord (f 0 (by decide))
  loop f b := f 0 (by decide) b
  ofWords_word := Bits.ofWord_toWord
  loop_eq _ _ := by simp [Nat.fold]

theorem fold_add {β : Type} (m n : Nat) (f : (i : Nat) → i < m + n → β → β) (b : β) :
    Nat.fold (m + n) f b =
      Nat.fold n (fun i h => f (m + i) (by omega)) (Nat.fold m (fun i h => f i (by omega)) b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.fold_succ]
    exact (Nat.fold_succ (m + n) f b).trans (congrArg _ (ih _))

/-! A pair uses the function that gives its words twice. Lean inlines a lambda that is used twice only if it is tiny, and else makes a closure of it
for each element. It always inlines a function that has a name and is marked `inline`. So here, and wherever the library hands a function to
`ofWords` or `loop`, the function has a name. -/

/-- `f`, for the first `m` places. -/
@[inline] def fstPart {γ : Type} {m n : Nat} (f : (i : Nat) → i < m + n → γ) (i : Nat) (h : i < m) : γ := f i (Nat.lt_add_right n h)

/-- `f`, for the places after the first `m`. -/
@[inline] def sndPart {γ : Type} {m n : Nat} (f : (i : Nat) → i < m + n → γ) (i : Nat) (h : i < n) : γ := f (m + i) (Nat.add_lt_add_left h m)

@[inline] instance instPair [Flat α] [Flat β] : Flat (α × β) where
  words := words α + words β
  words_pos := Nat.add_pos_left words_pos _
  word x i h := if h' : i < words α then word x.1 i h' else word x.2 (i - words α) (by omega)
  ofWords f := (ofWords (fstPart f), ofWords (sndPart f))
  loop f b := loop (α := β) (sndPart f) (loop (α := α) (fstPart f) b)
  ofWords_word x := by
    unfold fstPart sndPart
    ext1
    · refine Eq.trans (congrArg ofWords ?_) (ofWords_word x.1)
      funext i h; simp [h]
    · refine Eq.trans (congrArg ofWords ?_) (ofWords_word x.2)
      funext i h
      simp only [show ¬ words α + i < words α by omega, dite_false]
      congr 1; omega
  loop_eq f b := by simp only [loop_eq, fold_add]; rfl

/-- The layout of a type that is `β` under another name. -/
@[inline, instance_reducible] def ofIso [Flat β] (to : α → β) (of : β → α) (h : ∀ x, of (to x) = x) : Flat α where
  words := words β
  words_pos := words_pos
  word x := word (to x)
  ofWords f := of (ofWords f)
  loop := loop (α := β)
  ofWords_word x := by rw [ofWords_word, h]
  loop_eq := loop_eq

theorem word_inj [Flat α] {x y : α} (h : ∀ i h, word x i h = word y i h) : x = y := by
  rw [← ofWords_word x, ← ofWords_word y, show word x = word y from funext fun i => funext fun h' => h i h']

/-- `word x`, as a function with a name. -/
@[inline] def wordOf [Flat α] (x : α) (i : Nat) (h : i < words α) : UInt64 := word x i h

/-- `x`, built again from its words. The operations hand this to the code for rare cases. The common case then uses only the
fields of `x`, and the compiler does not have to make an object of it. -/
@[inline] def cold [Flat α] (x : α) : α := ofWords (wordOf x)

@[simp] theorem cold_eq [Flat α] (x : α) : cold x = x := ofWords_word x

/-- Whether the words before `i` and the `i`-th are the same. -/
@[inline] def sameWord [Flat α] (x y : α) (i : Nat) (h : i < words α) (same : Bool) : Bool := same && word x i h == word y i h

@[inline] def sameWords [Flat α] (x y : α) : Bool := loop (sameWord x y) true

theorem sameWords_iff [Flat α] {x y : α} : sameWords x y = true ↔ x = y := by
  have go : ∀ n (hn : n ≤ words α), Nat.fold n (fun i h => sameWord x y i (Nat.lt_of_lt_of_le h hn)) true = true ↔ ∀ i (h : i < n), word x i (Nat.lt_of_lt_of_le h hn) = word y i (Nat.lt_of_lt_of_le h hn) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.fold_succ, sameWord, Bool.and_eq_true, beq_iff_eq, ih (Nat.le_of_succ_le hn)]
      constructor
      · rintro ⟨h, e⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
        · exact h i h'
        · exact e
      · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩
  rw [sameWords, loop_eq]
  exact (go _ (Nat.le_refl _)).trans ⟨word_inj, by rintro rfl _ _; rfl⟩

/-- Two values are equal when their words are, so a type of fixed size needs no equality of its own. One that has it keeps it. -/
@[inline] instance (priority := low) instDecidableEq [Flat α] : DecidableEq α := fun _ _ => decidable_of_iff _ sameWords_iff

/-! ## Reading and writing at a word offset -/

/-- The value stored from word `o` on. -/
def readAt (α : Type) [Flat α] (b : ByteArray) (o : Nat) : α := ofWords fun i _ => W b (o + i)

/-- Store the words `g` from word `o` on. -/
def writeWords {n : Nat} (g : (i : Nat) → i < n → UInt64) (b : ByteArray) (o : Nat) : ByteArray :=
  Nat.fold n (fun i h b => setW b (o + i) (g i h)) b

theorem writeWords_succ {n : Nat} {g : (i : Nat) → i < n + 1 → UInt64} {b : ByteArray} {o : Nat} :
    writeWords g b o = setW (writeWords (n := n) (fun i h => g i (by omega)) b o) (o + n) (g n (by omega)) := by
  unfold writeWords; rw [Nat.fold_succ]

@[simp] theorem size_writeWords {n : Nat} {g : (i : Nat) → i < n → UInt64} {b : ByteArray} {o : Nat} : (writeWords g b o).size = b.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [writeWords_succ, size_setW, ih]

theorem W_writeWords {n : Nat} {g : (i : Nat) → i < n → UInt64} {b : ByteArray} {o : Nat} (h : 8 * (o + n) ≤ b.size) (j : Nat) :
    W (writeWords g b o) j = if h : o ≤ j ∧ j < o + n then g (j - o) (by omega) else W b j := by
  induction n with
  | zero => rw [dite_eq_right (by omega)]; rfl
  | succ n ih =>
    rw [writeWords_succ, W_setW _ (by rw [size_writeWords]; omega), ih (by omega)]
    by_cases e : j = o + n
    · subst e; simp
    · by_cases h3 : o ≤ j ∧ j < o + n
      · simp [e, h3, show j < o + (n + 1) by omega]
      · simp [e, h3, show ¬ (o ≤ j ∧ j < o + (n + 1)) by omega]

/-- Store `x` from word `o` on. -/
def writeAt [Flat α] (x : α) (b : ByteArray) (o : Nat) : ByteArray := writeWords (wordOf x) b o

@[simp] theorem size_writeAt [Flat α] {x : α} {b : ByteArray} {o : Nat} : (writeAt x b o).size = b.size := size_writeWords

theorem W_writeAt [Flat α] {x : α} {b : ByteArray} {o : Nat} (h : 8 * (o + words α) ≤ b.size) (j : Nat) :
    W (writeAt x b o) j = if h : o ≤ j ∧ j < o + words α then word x (j - o) (by omega) else W b j := W_writeWords h j

theorem readAt_writeAt [Flat α] {x : α} {b : ByteArray} {o : Nat} (h : 8 * (o + words α) ≤ b.size) :
    readAt α (writeAt x b o) o = x := by
  refine Eq.trans (congrArg ofWords ?_) (ofWords_word x)
  funext i hi
  rw [W_writeAt h, dite_eq_left (by omega)]
  congr 1; omega

theorem readAt_congr [Flat α] {b c : ByteArray} {o p : Nat} (h : ∀ i < words α, W b (o + i) = W c (p + i)) :
    readAt α b o = readAt α c p :=
  congrArg ofWords (funext fun i => funext fun hi => h i hi)

theorem readAt_writeAt_of_disjoint [Flat α] [Flat β] {x : β} {b : ByteArray} {o p : Nat} (h : 8 * (p + words β) ≤ b.size)
    (hd : o + words α ≤ p ∨ p + words β ≤ o) : readAt α (writeAt x b p) o = readAt α b o :=
  readAt_congr fun i hi => by rw [W_writeAt h, dite_eq_right (by omega)]

/-- The words from `o` on are those of the value that they give. A type can have words that no value has, such as a number that is too large for it. -/
def CleanAt (α : Type) [Flat α] (b : ByteArray) (o : Nat) : Prop := ∀ i h, W b (o + i) = word (readAt α b o) i h

theorem cleanAt_of_words [Flat α] {x : α} {b : ByteArray} {o : Nat} (h : ∀ i h, W b (o + i) = word x i h) : CleanAt α b o := fun i hi => by
  have : readAt α b o = x := (congrArg ofWords (funext fun i => funext fun hi => h i hi)).trans (ofWords_word x)
  rw [this, h]

theorem CleanAt.congr [Flat α] {b c : ByteArray} {o p : Nat} (hc : CleanAt α b o) (h : ∀ i < words α, W c (p + i) = W b (o + i)) : CleanAt α c p :=
  fun i hi => by rw [readAt_congr h, h i hi, hc i hi]

theorem add_toNat {o : USize} {i n : Nat} (h : o.toNat + i < n) (hn : n ≤ USize.size) :
    (o + USize.ofNat i).toNat = o.toNat + i := by
  rw [USize.toNat_add, USize.toNat_ofNat_of_lt' (by omega)]
  exact Nat.mod_eq_of_lt (show _ < USize.size by omega)

/-- Word `i` from word `o` on. -/
@[inline] def wordU {n : Nat} (b : @& ByteArray) (o : USize) (hf : b.size < USize.size) (h : 8 * (o.toNat + n) ≤ b.size)
    (i : Nat) (hi : i < n) : UInt64 :=
  getU b (o + USize.ofNat i) hf (by rw [add_toNat (n := b.size) (by omega) (by omega)]; omega)

/-- `readAt`, as compiled. -/
@[inline] def readU (α : Type) [Flat α] (b : @& ByteArray) (o : USize) (hf : b.size < USize.size)
    (h : 8 * (o.toNat + words α) ≤ b.size) : α :=
  ofWords (wordU b o hf h)

theorem readU_eq [Flat α] {b : ByteArray} {o : USize} {hf h} : readU α b o hf h = readAt α b o.toNat := by
  unfold readU readAt wordU
  congr 1; funext i hi
  rw [getU_eq, add_toNat (n := b.size) (by omega) (by omega)]

/-- Write word `i` of `g` at `o + i`. -/
@[inline] def putWord {m : Nat} (g : (i : Nat) → i < m → UInt64) {n : Nat} (o : USize) (hf : n < USize.size) (h : 8 * (o.toNat + m) ≤ n)
    (i : Nat) (hi : i < m) (c : {c : ByteArray // c.size = n}) : {c : ByteArray // c.size = n} :=
  ⟨setU c.1 (o + USize.ofNat i) (g i hi) (by rw [c.2]; exact hf)
    (by rw [add_toNat (n := n) (by omega) (by omega), c.2]; omega), by rw [setU_eq, size_setW, c.2]⟩

theorem fold_putWord {m : Nat} {g : (i : Nat) → i < m → UInt64} {b : ByteArray} {o : USize} {hf : b.size < USize.size} {h} :
    (Nat.fold m (putWord g o hf h) ⟨b, rfl⟩).1 = writeWords g b o.toNat := by
  unfold putWord
  have : ∀ n (hn : n ≤ m), (Nat.fold n (fun i hi (c : {c : ByteArray // c.size = b.size}) =>
      (⟨setU c.1 (o + USize.ofNat i) (g i (by omega)) (by rw [c.2]; exact hf)
        (by rw [add_toNat (n := b.size) (by omega) (by omega), c.2]; omega),
        by rw [setU_eq, size_setW, c.2]⟩ : {c : ByteArray // c.size = b.size})) ⟨b, rfl⟩).1 =
      writeWords (fun i (h : i < n) => g i (by omega)) b o.toNat := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Nat.fold_succ, writeWords_succ]
      rw [setU_eq, add_toNat (n := b.size) (by omega) (by omega)]
      exact congrArg (fun c => setW c _ _) (ih (by omega))
  exact this _ (Nat.le_refl _)

/-- Write the words `g` from `o` on. -/
@[inline] def writeWordsU [Flat α] (g : (i : Nat) → i < words α → UInt64) (b : ByteArray) (o : USize) (hf : b.size < USize.size)
    (h : 8 * (o.toNat + words α) ≤ b.size) : ByteArray :=
  (loop (α := α) (putWord g o hf h) ⟨b, rfl⟩).1

theorem writeWordsU_eq_words [Flat α] {g : (i : Nat) → i < words α → UInt64} {b : ByteArray} {o : USize} {hf h} :
    writeWordsU g b o hf h = writeWords g b o.toNat := by
  unfold writeWordsU; rw [loop_eq]; exact fold_putWord

/-- `writeAt`, as compiled. -/
@[inline] def writeU [Flat α] (x : α) (b : ByteArray) (o : USize) (hf : b.size < USize.size)
    (h : 8 * (o.toNat + words α) ≤ b.size) : ByteArray := writeWordsU (wordOf x) b o hf h

theorem writeU_eq [Flat α] {x : α} {b : ByteArray} {o : USize} {hf h} : writeU x b o hf h = writeAt x b o.toNat := writeWordsU_eq_words

/-- Copy word `p + i` to `o + i`. -/
@[inline] def copyWord {m n : Nat} (o p : USize) (hf : n < USize.size) (h : 8 * (o.toNat + m) ≤ n) (h' : 8 * (p.toNat + m) ≤ n)
    (i : Nat) (hi : i < m) (c : {c : ByteArray // c.size = n}) : {c : ByteArray // c.size = n} :=
  let w := getU c.1 (p + USize.ofNat i) (by rw [c.2]; exact hf) (by rw [add_toNat (n := n) (by omega) (by omega), c.2]; omega)
  ⟨setU c.1 (o + USize.ofNat i) w (by rw [c.2]; exact hf)
    (by rw [add_toNat (n := n) (by omega) (by omega), c.2]; omega), by rw [setU_eq, size_setW, c.2]⟩

theorem fold_copyWord {m : Nat} {b : ByteArray} {o p : USize} {hf : b.size < USize.size} {h h'} (hd : o.toNat + m ≤ p.toNat ∨ p.toNat + m ≤ o.toNat) :
    (Nat.fold m (copyWord o p hf h h') ⟨b, rfl⟩).1 = writeWords (fun i (_ : i < m) => W b (p.toNat + i)) b o.toNat := by
  unfold copyWord
  have : ∀ n (hn : n ≤ m), (Nat.fold n (fun i hi (c : {c : ByteArray // c.size = b.size}) =>
      (⟨setU c.1 (o + USize.ofNat i) (getU c.1 (p + USize.ofNat i) (by rw [c.2]; exact hf) (by rw [add_toNat (n := b.size) (by omega) (by omega), c.2]; omega))
        (by rw [c.2]; exact hf) (by rw [add_toNat (n := b.size) (by omega) (by omega), c.2]; omega),
        by rw [setU_eq, size_setW, c.2]⟩ : {c : ByteArray // c.size = b.size})) ⟨b, rfl⟩).1 =
      writeWords (fun i (_ : i < n) => W b (p.toNat + i)) b o.toNat := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Nat.fold_succ, writeWords_succ]
      rw [setU_eq, getU_eq, add_toNat (n := b.size) (by omega) (by omega), add_toNat (n := b.size) (by omega) (by omega), ih (by omega),
        W_writeWords (by omega), dite_eq_right (by omega)]
  exact this _ (Nat.le_refl _)

/-- Copy the words of one value from `p` to `o`. The block is never held twice, so this edits it in place. -/
@[inline] def copyWordsU (α : Type) [Flat α] (b : ByteArray) (o p : USize) (hf : b.size < USize.size) (h : 8 * (o.toNat + words α) ≤ b.size)
    (h' : 8 * (p.toNat + words α) ≤ b.size) : ByteArray :=
  (loop (α := α) (copyWord o p hf h h') ⟨b, rfl⟩).1

theorem copyWordsU_eq [Flat α] {b : ByteArray} {o p : USize} {hf h h'} (hd : o.toNat + words α ≤ p.toNat ∨ p.toNat + words α ≤ o.toNat) :
    copyWordsU α b o p hf h h' = writeWords (fun i (_ : i < words α) => W b (p.toNat + i)) b o.toNat := by
  unfold copyWordsU; rw [loop_eq]; exact fold_copyWord hd

theorem fold_and (n : Nat) (p : (i : Nat) → i < n → Bool) (acc : Bool) :
    Nat.fold n (fun i h acc => acc && p i h) acc = true ↔ acc = true ∧ ∀ i h, p i h = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fold_succ, Bool.and_eq_true, ih fun i h => p i (by omega)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun i h => ?_⟩
      by_cases e : i = n
      · subst e; exact h3
      · exact h2 i (by omega)
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun i h => h2 i (by omega)⟩, h2 n (by omega)⟩

@[inline] def zeroWord [Flat α] (g : (i : Nat) → i < words α → UInt64) (i : Nat) (h : i < words α) (acc : Bool) : Bool := acc && g i h == 0

/-- Whether all the words are 0. -/
@[inline] def zeroWords [Flat α] (g : (i : Nat) → i < words α → UInt64) : Bool := loop (α := α) (zeroWord g) true

@[inline] def isZero [Flat α] (x : α) : Bool := zeroWords (wordOf x)

theorem isZero_iff_word [Flat α] {x : α} : isZero x = true ↔ ∀ i h, word x i h = 0 := by
  unfold isZero zeroWords zeroWord wordOf
  rw [loop_eq, fold_and]
  simp only [true_and, beq_iff_eq]

theorem writeWordsU_eq [Flat α] {g : (i : Nat) → i < words α → UInt64} {x : α} {b : ByteArray} {o : USize} {hf h} (hg : g = wordOf x) :
    writeWordsU g b o hf h = writeAt x b o.toNat := by subst hg; exact writeU_eq

/-- Here and not in `Bits`, because it needs a newer Lean. -/
@[inline] instance : Bits Char where
  bits := 21
  bits_le := by decide
  toWord c := c.val.toUInt64
  ofWord w := if h : w.toUInt32.IsValidChar then ⟨w.toUInt32, h⟩ else 'A'
  ofWord_toWord c := by simp [c.isValidChar_val]
  toWord_lt c := by
    have h : c.val.toNat.IsValidChar := c.isValidChar_val
    change _ < _ ∨ _ < _ ∧ _ < _ at h
    rw [UInt32.toNat_toUInt64]
    omega

/-- One word more than `α`. -/
@[inline] instance (priority := low - 1) {α : Type} [Flat α] : Flat (Option α) :=
  Flat.ofIso (Bits.ofOption (Flat.ofWords fun _ _ => 0)) Bits.toOption (Bits.toOption_ofOption _)

end Flat
