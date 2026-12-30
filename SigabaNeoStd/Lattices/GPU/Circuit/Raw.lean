import SigabaNeoStd.Lattices.GPU.Run.Raw.IO
import SigabaNeoStd.Lattices.GPU.Circuit.Dwords

/-! The same packed-word boundary serves the two original MxxRawMatrixLimb
storage widths. In particular a four-byte word is widened without a sign. -/
namespace SigabaNeo.Lattices.GPU.Raw
open Fixed Hardware PtxSym
open Fixed.Unsigned (Word Context U64)

variable {w n m : ℕ}

def unpack (w : ℕ) (x : BitVec m) (i : ℕ) :=
  UInt64.ofNat (Unsigned.blockAt (8*w) x i).toNat

def pack (w n : ℕ) (f : ℕ → UInt64) :=
  Unsigned.pack n (fun i => BitVec.ofNat (8*w) (f i).toNat)

def encode (w n : ℕ) (x : BitVec (8*w*n)) := Raw.array w n (unpack w x)

theorem eight (x : BitVec m) : unpack 8 x = Unsigned.wordAt x := by
  funext i
  change UInt64.ofNat (Unsigned.wordAt x i).toNat = _
  rw [UInt64.ofNat_toNat]

theorem encode_pack (hw : w = 4 ∨ w = 8) (n : ℕ) (f : Words) :
    encode w n (pack w n f) = Raw.array w n f := by
  rcases hw with rfl|rfl
  · exact buffer32_packed n f
  · rw [encode,eight]
    apply ofWords_congr
    intro i hi
    apply UInt64.toNat_inj.mp
    change (Unsigned.blockAt 64 (pack 8 n f) i).toNat = _
    rw [pack,Unsigned.blockAt_pack _ _ hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (f i).toNat_lt]

theorem injective (hw : w = 4 ∨ w = 8) (n : ℕ) : Function.Injective (encode w n) := by
  rcases hw with rfl|rfl
  · exact buffer32_injective n
  · intro x y he
    rw [encode,eight,encode,eight] at he
    exact buffer_injective n he

theorem unpack_bits (hw : w = 4 ∨ w = 8) (a : BitVec m) (i : ℕ) :
    BitVec.ofNat (8*w) (unpack w a i).toNat = Unsigned.blockAt (8*w) a i := by
  have h : (Unsigned.blockAt (8*w) a i).toNat < 2^64 :=
    (Unsigned.blockAt _ _ _).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [unpack,toNat_ofNat_lt h,BitVec.ofNat_toNat,BitVec.setWidth_eq]

def width (hw : w = 4 ∨ w = 8) (n : ℕ) (hn : 0 < n) : Fixed.Width :=
  ⟨8*w*n,Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hn⟩

def reply (hw : w = 4 ∨ w = 8) (hn : 0 < n) (v : Env [.uint (width hw n hn)]) : Reply 1 :=
  Reply.single 0 (encode w n (v.get .here).data)

theorem faithful (hw : w = 4 ∨ w = 8) (hn : 0 < n) : Function.Injective (reply hw hn) := by
  intro a b h
  match a,b with
  | .cons ⟨x⟩ .nil, .cons ⟨y⟩ .nil =>
    have he : x = y := injective hw n (congrArg Reply.view h)
    rw [he]

variable {C : Context}

def widen (w : ℕ) (a : Word C m) (i : ℕ) : U64 C := (a.slice (8*w*i) (8*w)).slice 0 64

theorem value_widen (w : ℕ) (a : Word C m) (i : ℕ) (x : C.Input) :
    (widen w a i).value x = unpack w (a.bits x) i := by
  apply UInt64.toNat_inj.mp
  change ((widen w a i).bits x).toNat = _
  rw [widen,Word.bits_slice,Word.bits_slice,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  rfl

theorem truncate_unpack (hw : w = 4 ∨ w = 8) (a : BitVec m) (i : ℕ) :
    truncate w (unpack w a i) = unpack w a i := by
  have lt := (Unsigned.blockAt (8*w) a i).isLt
  rw [← UInt64.toNat_inj,truncate_val hw,unpack,toNat_ofNat_lt
    (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),Nat.mod_eq_of_lt lt]

end SigabaNeo.Lattices.GPU.Raw
