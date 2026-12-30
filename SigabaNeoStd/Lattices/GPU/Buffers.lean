import SigabaNeoStd.GPU.Certificate
import SigabaNeoStd.Circuit.Unsigned.Array
import SigabaNeoStd.Circuit.Unsigned.Interface
import SigabaNeoStd.Lattices.GPU.Run.Words

/-! # Canonical word-array ports

A contiguous unsigned input port represents consecutive little-endian u64 words.
Encoding and decoding are inverse, with no reduction modulo a lattice parameter.
-/
namespace SigabaNeo.Lattices.GPU

open Fixed Hardware PtxSym
open Fixed.Unsigned (Word U64)

variable {n m a : ℕ} {Γ : List Ty}

def byteWidth (n : ℕ) (h : 0 < n) : Width := ⟨8*n, by omega⟩

abbrev octet : Width := byteWidth 1 (by decide)

def wordsWidth (n : ℕ) (h : 0 < n) : Width := ⟨64*n, by omega⟩

def packWords (n : ℕ) (f : ℕ → UInt64) : BitVec (64*n) :=
  Unsigned.pack n (fun i => (f i).toBitVec)

theorem read_packWords (f : ℕ → UInt64) (i : ℕ) (hi : i < n) :
    Unsigned.wordAt (packWords n f) i = f i :=
  UInt64.toBitVec_inj.mp (Unsigned.blockAt_pack (fun j => (f j).toBitVec) i hi)

theorem word_ext {x y : BitVec (64*n)}
    (h : ∀ i < n, Unsigned.wordAt x i = Unsigned.wordAt y i) : x = y :=
  Unsigned.block_ext fun i hi => congrArg UInt64.toBitVec (h i hi)

theorem packWords_eq_collect {C : Unsigned.Context} {f : ℕ → UInt64} {g : ℕ → U64 C}
    {x : C.Input} (h : ∀ i < n, f i = (g i).value x) :
    packWords n f = (Word.collect g n).bits x := by
  apply word_ext
  intro i hi
  rw [read_packWords f i hi, Word.wordAt_collect g x i hi, h i hi]

theorem ofWords_congr {f g : ℕ → UInt64} (h : ∀ i < n, f i = g i) :
    ofWords n f = ofWords n g := by
  refine congrArg ByteArray.mk (congrArg Array.ofFn (funext fun i => ?_))
  rw [h (i.val / 8) (by omega)]

theorem read_ofWords (f : ℕ → UInt64) (i : ℕ) (hi : i < n) :
    wordAt (ofWords n f) i = f i := by
  let v : Fin n → ZMod (2 ^ 64) := fun j => (f j.val).toNat
  have hv (j : Fin n) : f j.val = UInt64.ofNat (v j).val := by
    dsimp only [v]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (f j.val).toNat_lt, UInt64.ofNat_toNat]
  rw [ofWords_eq v hv]
  exact (wordAt_encode v ⟨i, hi⟩).trans (hv ⟨i, hi⟩).symm

def buffer (x : BitVec (64*n)) : ByteArray := ofWords n (Unsigned.wordAt x)

@[simp] theorem buffer_size (x : BitVec (64*n)) : (buffer x).size = 8*n := ofWords_size _ _

@[simp] theorem wordAt_buffer (x : BitVec (64*n)) (i : ℕ) :
    wordAt (buffer x) i = Unsigned.wordAt x i := by
  by_cases hi : i < n
  · exact read_ofWords _ i hi
  · have h : ¬8 * i + 8 ≤ (buffer x).data.size := by
      change ¬8 * i + 8 ≤ (buffer x).size
      rw [buffer_size]
      omega
    have hx := x.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 64*n ≤ 64*i by omega))
    apply UInt64.toNat_inj.mp
    rw [Unsigned.wordAt_toNat, Nat.div_eq_of_lt hx, Nat.zero_mod]
    simp only [wordAt, readU64LE, dite_eq_right h]
    rfl

theorem buffer_injective (n : ℕ) : Function.Injective (@buffer n) := by
  intro x y he
  apply word_ext
  intro i _
  rw [← wordAt_buffer, ← wordAt_buffer, he]

@[simp] theorem buffer_packWords (n : ℕ) (f : ℕ → UInt64) :
    buffer (packWords n f) = ofWords n f :=
  ofWords_congr (read_packWords f)

/-- The canonical residue port uses the same layout as the ABI vector codec. -/
def packResidues {q : ℕ} (z : Fin n → ZMod q) : BitVec (64*n) :=
  packWords n (fun i => UInt64.ofNat (if hi : i < n then z ⟨i,hi⟩ else 0).val)

@[simp] theorem buffer_packResidues {q : ℕ} (z : Fin n → ZMod q) :
    buffer (packResidues z) = encodeU64Vec z := by
  rw [packResidues, buffer_packWords]
  exact ofWords_eq z (by intro i; rw [dite_eq_left i.isLt])

theorem packResidues_injective {q : ℕ} [NeZero q] (hq : q ≤ 2^64) :
    Function.Injective (packResidues (n := n) (q := q)) := by
  intro a b h
  apply encodeU64Vec_injective hq
  rw [← buffer_packResidues, ← buffer_packResidues, h]

def output (hn : 0 < n) (f : ℕ → UInt64) : Env [.uint (wordsWidth n hn)] :=
  .cons ⟨packWords n f⟩ .nil

def encodeOutput (hn : 0 < n) (x : Env [.uint (wordsWidth n hn)]) : Reply 1 :=
  ⟨0, fun _ => buffer (n := n) (x.get .here).data⟩

theorem encodeOutput_injective (hn : 0 < n) : Function.Injective (encodeOutput hn) := by
  intro x y h
  match x, y with
  | .cons ⟨x⟩ .nil, .cons ⟨y⟩ .nil =>
    have he : x = y := buffer_injective n (congrArg Reply.view h)
    rw [he]

@[simp] theorem encodeOutput_output (hn : 0 < n) (f : ℕ → UInt64) :
    encodeOutput hn (output hn f) = Reply.single 0 (ofWords n f) := by
  change Reply.single 0 (buffer (packWords n f)) = _
  rw [buffer_packWords]

/-- This is the single machine interface shared by the status-zero word kernels. -/
def vectorKernel (hn : 0 < n) (image : Artifact) (call : Env Γ → Call a)
    (coinBytes : ℕ) (f : Env Γ → ByteArray → ℕ → UInt64) :
    Kernel a Γ [.uint (wordsWidth n hn)] where
  image := image
  call := call
  coinBytes := coinBytes
  run x r := output hn (f x r)
  encode := encodeOutput hn
  faithful := encodeOutput_injective hn

theorem vector_realizes {order : ExecutionOrder} {hn : 0 < n} {art : Artifact} {call : Env Γ → Call a} {count : ℕ}
    {f : Env Γ → ByteArray → ℕ → UInt64} {prog : PTX.PtxProgram}
    (hd : PTX.decodePtx art = some prog)
    (hfit : ∀ x, (call x).Fits count)
    (hr : ∀ x (b : ByteArray), b.size = count → (call x).Executes prog b ⟨0, fun _ => ofWords n (f x b)⟩ order) :
    (vectorKernel hn art call count f).Realizes order := by
  refine ⟨prog, hd, fun x => ⟨hfit x, fun b hb => ?_⟩⟩
  change (call x).Executes prog b (encodeOutput hn (output hn (f x b))) order
  rw [encodeOutput_output]
  exact hr x b hb

end SigabaNeo.Lattices.GPU
