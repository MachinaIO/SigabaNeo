import SigabaNeoStd.Lattices.GPU.Circuit.Vector
import SigabaNeoStd.Lattices.GPU.Run.Dwords

/-! Unsigned 32-bit ports. PTX narrows at uint32_t boundaries, while
the circuit may keep wider intermediate values. -/

namespace SigabaNeo.Lattices.GPU

open Fixed Hardware PtxSym
open Fixed.Unsigned (Word U64 Context)

variable {C : Context} {n m : ℕ}

def width32 (n : ℕ) (h : 0 < n) : Width := ⟨32*n, by omega⟩
abbrev port32 (n : ℕ) (hn : 0 < n) := Ty.uint (width32 n hn)

def word32 (x : BitVec m) (i : ℕ) := UInt64.ofNat (Unsigned.blockAt 32 x i).toNat

theorem word32_toNat (x : BitVec m) (i : ℕ) :
    (word32 x i).toNat = (Unsigned.blockAt 32 x i).toNat :=
  toNat_ofNat_lt (by have := (Unsigned.blockAt 32 x i).isLt; omega)

theorem low32_word32 (x : BitVec m) (i : ℕ) : low32 (word32 x i) = word32 x i :=
  low32_ofNat (Unsigned.blockAt 32 x i).isLt

def packed32 (n : ℕ) (f : Words) : BitVec (32*n) :=
  Unsigned.pack n (fun i => BitVec.ofNat 32 (f i).toNat)

theorem word32_packed (f : Words) (i : ℕ) (hi : i < n) :
    word32 (packed32 n f) i = low32 (f i) := by
  unfold word32 packed32
  rw [Unsigned.blockAt_pack _ _ hi, BitVec.toNat_ofNat]; rfl

def buffer32 (x : BitVec (32*n)) : ByteArray := ofDwords n (word32 x)

theorem buffer32_packed (n : ℕ) (f : Words) :
    buffer32 (packed32 n f) = ofDwords n f := by
  apply ofDwords_congr
  intro i hi
  rw [low32_word32,word32_packed f _ hi]

theorem buffer32_injective (n : ℕ) : Function.Injective (@buffer32 n) := by
  intro x y h
  apply Unsigned.block_ext
  intro i hi
  have e := ofDwords_inj (f := word32 x) (g := word32 y) h hi
  rw [low32_word32,low32_word32] at e
  apply BitVec.eq_of_toNat_eq
  rw [← word32_toNat, ← word32_toNat,e]

def dwordOutput (h : 0 < n) (f : Words) : Env [port32 n h] :=
  .cons ⟨packed32 n f⟩ .nil

def dwordEncode (h : 0 < n) (x : Env [port32 n h]) : Reply 1 :=
  ⟨0, fun _ => buffer32 (n := n) (x.get .here).data⟩

theorem dword_faithful (h : 0 < n) : Function.Injective (dwordEncode h) := by
  intro a b e
  match a,b with
  | .cons ⟨x⟩ .nil, .cons ⟨y⟩ .nil =>
    have eq : x = y := buffer32_injective n (congrArg Reply.view e)
    rw [eq]

theorem dword_reply (h : 0 < n) (f : Words) :
    dwordEncode h (dwordOutput h f) = Reply.single 0 (ofDwords n f) := by
  change Reply.single 0 (buffer32 (packed32 n f)) = _
  rw [buffer32_packed]

/-- Widening uses zero extension, including for a partially filled final word. -/
def readDword (a : Word C m) (i : ℕ) : U64 C := (a.slice (32*i) 32).slice 0 64

theorem value_readDword (a : Word C m) (x : C.Input) (i : ℕ) :
    (readDword a i).value x = word32 (a.bits x) i := by
  apply UInt64.toNat_inj.mp
  change ((readDword a i).bits x).toNat = _
  rw [readDword, Word.bits_slice, Word.bits_slice,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  rfl

def narrow (a : U64 C) : U64 C := readDword a 0

theorem value_narrow (a : U64 C) (x : C.Input) :
    (narrow a).value x = low32 (a.value x) := by
  rw [narrow,value_readDword,word32,Unsigned.blockAt_toNat,Nat.mul_zero,Nat.pow_zero,Nat.div_one]
  rfl

def collect32 (f : Wires C) (n : ℕ) :=
  Word.collectBlocks (fun i => (f i).slice 0 32) n

theorem packed32_eq {x : C.Input} {f : Words} {g : Wires C}
    (h : ∀ i < n, (g i).value x = f i) :
    packed32 n f = (collect32 g n).bits x := by
  apply Unsigned.block_ext
  intro i hi
  rw [packed32,Unsigned.blockAt_pack _ _ hi,collect32,Word.blockAt_collect _ _ _ hi,
    Word.bits_slice,← h i hi]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  rfl

end SigabaNeo.Lattices.GPU
