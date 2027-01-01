module

public import Std
public meta import Lean.Elab.Command

@[expose] public section

/-! # 64-bit words of a `ByteArray`, for Lean before 4.38

Lean has `ByteArray.ugetUInt64LE` and `usetUInt64LE` itself from 4.38 on. For older versions they are defined here, in the same way. Their compiled code is one load and one store, and is trusted, as Lean's own is. -/

open Lean Elab Command in
/-- The command, if `n` isn't there yet. -/
elab "unless_defined " n:ident c:command : command => do unless (← getEnv).contains n.getId do elabCommand c

namespace ByteArray

unless_defined ByteArray.ugetUInt64LE
/-- The word in the eight bytes from the offset `i` on. -/
@[extern c inline "({ uint64_t v; __builtin_memcpy(&v, lean_sarray_cptr(#1) + #2, 8); __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__ ? v : __builtin_bswap64(v); })"]
def ugetUInt64LE (a : @& ByteArray) (i : USize) (h : i.toNat + 8 ≤ a.size := by get_elem_tactic) : UInt64 :=
  have hk {k} (hk : k < 8) : i.toNat + k < a.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
  (a[i.toNat + 0]'(hk (by decide))).toUInt64 |||
  (a[i.toNat + 1]'(hk (by decide))).toUInt64 <<< 8 |||
  (a[i.toNat + 2]'(hk (by decide))).toUInt64 <<< 16 |||
  (a[i.toNat + 3]'(hk (by decide))).toUInt64 <<< 24 |||
  (a[i.toNat + 4]'(hk (by decide))).toUInt64 <<< 32 |||
  (a[i.toNat + 5]'(hk (by decide))).toUInt64 <<< 40 |||
  (a[i.toNat + 6]'(hk (by decide))).toUInt64 <<< 48 |||
  (a[i.toNat + 7]'(hk (by decide))).toUInt64 <<< 56

unless_defined ByteArray.usetUInt64LE
/-- Put the word `v` into the eight bytes from the offset `i` on. -/
@[extern c inline "({ lean_object * r = lean_sarray_ensure_exclusive(#1); struct __attribute__((packed)) { uint64_t v; } * p = (void *)(lean_sarray_cptr(r) + #2); p->v = __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__ ? #3 : __builtin_bswap64(#3); r; })"]
def usetUInt64LE (a : ByteArray) (i : USize) (v : UInt64) (_h : i.toNat + 8 ≤ a.size := by get_elem_tactic) : ByteArray :=
  a.set! i.toNat v.toUInt8 |>.set! (i.toNat + 1) (v >>> 8).toUInt8
    |>.set! (i.toNat + 2) (v >>> 16).toUInt8 |>.set! (i.toNat + 3) (v >>> 24).toUInt8
    |>.set! (i.toNat + 4) (v >>> 32).toUInt8 |>.set! (i.toNat + 5) (v >>> 40).toUInt8
    |>.set! (i.toNat + 6) (v >>> 48).toUInt8 |>.set! (i.toNat + 7) (v >>> 56).toUInt8

end ByteArray

/-! The names of 4.39 for what `Char` was before. -/

unless_defined Nat.IsValidChar
abbrev Nat.IsValidChar (n : Nat) : Prop := n.isValidChar
unless_defined UInt32.IsValidChar
abbrev UInt32.IsValidChar (n : UInt32) : Prop := n.isValidChar
unless_defined Char.isValidChar_val
theorem Char.isValidChar_val (c : Char) : c.val.IsValidChar := c.valid
