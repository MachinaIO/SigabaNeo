import SigabaNeoStd.Lattices.GPU.Circuit.Vector

/-! Word operations with the exact shift count and truncation conventions used by the
PTX interpreter. The counts are static launch parameters or lane indices. -/
namespace SigabaNeo.Lattices.GPU

open Fixed.Unsigned PtxSym

variable {C : Context}

def shl (a : U64 C) (k : UInt64) : U64 C := a.shiftLeft (Nat.min (k.toNat % 2^32) 64)
def shr (a : U64 C) (k : UInt64) : U64 C := a.shr (Nat.min (k.toNat % 2^32) 64)

theorem value_shl (a : U64 C) (k : UInt64) (x : C.Input) :
    (shl a k).value x = shl64 (a.value x) k := by
  apply UInt64.toNat_inj.mp
  simp only [shl, Word.value_shiftLeft, shl64, UInt64.toNat_ofNat', Nat.mod_mod]

theorem value_shr (a : U64 C) (k : UInt64) (x : C.Input) :
    (shr a k).value x = shrw 64 (a.value x) k := by
  rw [shr, Word.value_shr, shrw, Nat.mod_eq_of_lt (a.value x).toNat_lt]

theorem value_hi (a b : U64 C) (x : C.Input) :
    (a.high b).value x = hi64 (a.value x) (b.value x) := Word.value_high a b x

def bitNot (a : U64 C) : U64 C := ((Word.lit 0).sub a).sub (.lit 1)

theorem value_bitNot (a : U64 C) (x : C.Input) : (bitNot a).value x = ~~~a.value x := by
  simp only [bitNot, Word.value_sub, Word.value_lit]
  apply UInt64.toBitVec_inj.mp
  change (0#64 - (a.value x).toBitVec) - 1#64 = ~~~(a.value x).toBitVec
  rw [BitVec.zero_sub, BitVec.not_eq_neg_add]

def bitOr (a b : U64 C) : U64 C := bitNot ((bitNot a).bitAnd (bitNot b))

theorem value_bitOr (a b : U64 C) (x : C.Input) :
    (bitOr a b).value x = a.value x ||| b.value x := by
  simp only [bitOr, value_bitNot, Word.value_bitAnd]
  apply UInt64.toBitVec_inj.mp
  change ~~~(~~~(a.value x).toBitVec &&& ~~~(b.value x).toBitVec) =
    (a.value x).toBitVec ||| (b.value x).toBitVec
  rw [BitVec.not_and, BitVec.not_not, BitVec.not_not]

end SigabaNeo.Lattices.GPU
