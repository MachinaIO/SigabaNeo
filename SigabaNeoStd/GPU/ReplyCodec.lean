import SigabaNeoStd.GPU.Certificate
import SigabaNeoStd.Circuit.Unsigned.Array

/-! # Lossless fixed ports for a byte buffer and its status -/

namespace SigabaNeo.Hardware.ReplyCodec

open SigabaNeo.Fixed SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

/-- Raw bytes, with byte zero at the bottom of the word. -/
def read (n : ℕ) (b : ByteArray) : BitVec (8*n) :=
  Unsigned.pack n (fun i => (b.data.getD i 0).toBitVec)

theorem read_at {n : ℕ} (b : ByteArray) {i : ℕ} (hi : i < n) :
    (read n b).toNat / 2^(8*i) % 256 = (b.data.getD i 0).toNat := by
  change (read n b).toNat / 2^(8*i) % 2^8 = _
  rw [← Unsigned.blockAt_toNat,read,Unsigned.blockAt_pack _ _ hi]
  rfl

theorem read_tape {n : ℕ} (r : Tape (8*n)) : read n (tapeBytes r) = BitVec.ofFin r := by
  apply Unsigned.block_ext
  intro i hi
  apply BitVec.eq_of_toNat_eq
  rw [Unsigned.blockAt_toNat,Unsigned.blockAt_toNat]
  exact (read_at _ hi).trans (tapeBytes_get r i hi)

theorem tape_read {n : ℕ} (b : ByteArray) (h : b.size = n) :
    tapeBytes (read n b).toFin = b := by
  obtain ⟨f,rfl⟩ := bytesOfFn_surjective b h
  obtain ⟨r,rfl⟩ := (digitsEquiv n).surjective f
  change tapeBytes (read n (tapeBytes r)).toFin = tapeBytes r
  rw [read_tape]

def width (n : ℕ) : Width := ⟨32+8*n,by omega⟩

def join (n : ℕ) (r : Reply 1) : BitVec (width n).n :=
  r.status.toBitVec ++ read n r.view

def env (n : ℕ) (r : Reply 1) : Env [.uint (width n)] :=
  .cons ⟨join n r⟩ .nil

def encode (n : ℕ) (x : Env [.uint (width n)]) : Reply 1 :=
  let v := (x.get .here).data
  .single ⟨v.extractLsb' (8*n) 32⟩ (tapeBytes (v.extractLsb' 0 (8*n)).toFin)

theorem exact_reply {n : ℕ} {r : Reply 1} (size : r.view.size = n) :
    encode n (env n r) = r := by
  have same : r = Reply.single r.status r.view := by
    rcases r with ⟨s,f⟩
    congr 1
    funext i; fin_cases i; rfl
  change Reply.single ⟨(r.status.toBitVec ++ read n r.view).extractLsb' (8*n) 32⟩
    (tapeBytes ((r.status.toBitVec ++ read n r.view).extractLsb' 0 (8*n)).toFin) = _
  rw [BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right,tape_read _ size]
  exact same.symm

theorem faithful (n : ℕ) : Function.Injective (encode n) := by
  apply Function.LeftInverse.injective (g:=env n)
  intro arg
  cases arg
  rename_i v vs
  cases vs
  let x : BitVec (32+8*n) := v.data
  change Bundle.cons (F:=Val) (Γ:=[]) (t:=.uint (width n))
    ⟨x.extractLsb' (8*n) 32 ++ read n (tapeBytes (x.extractLsb' 0 (8*n)).toFin)⟩ .nil =
      .cons ⟨x⟩ .nil
  rw [read_tape]
  exact congrArg (fun z => Bundle.cons (F:=Val) (Γ:=[]) (t:=.uint (width n)) ⟨z⟩ .nil)
    (BitVec.extractLsb'_append_extractLsb' (w:=32) (len:=8*n) (x:=x))

end SigabaNeo.Hardware.ReplyCodec
