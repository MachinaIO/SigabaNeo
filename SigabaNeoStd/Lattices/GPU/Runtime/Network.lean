import SigabaNeoStd.Lattices.GPU.Runtime.Ports
import SigabaNeoStd.GPU.ReplyCodec
import SigabaNeoStd.Circuit.Unsigned.NatWire
import SigabaNeoStd.Circuit.Unsigned.Lookup

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

/-! The ABI exposes words, never data-dependent circuit constructors. Word zero
is at the bottom of each bus and the return status occupies the top 32 bits. -/
abbrev Words := ℕ → ℕ
abbrev Bus (C : Context) := ℕ → NatWire C

namespace Network
variable {C : Context} {w n : ℕ}

def values (x : Bus C) (r : C.Input) : Words := fun i ↦ (x i).read r

def load (x : Bus C) (w i : ℕ) := (x i).clip (8*w)

theorem read_load (x : Bus C) (w i : ℕ) (r : C.Input) :
    (load x w i).read r = values x r i % 2^(8*w) := NatWire.read_clip ..

def ports (w n : ℕ) (data : Bus C) : Word C (8*(w*n)) :=
  (Word.collectBlocks (fun i ↦ (data i).low (8*w)) n).cast (Nat.mul_assoc ..)

theorem ports_at (data : Bus C) (r : C.Input) (i : ℕ) (hi : i < n) :
    ((ports w n data).bits r).toNat / 2^(8*w*i) % 2^(8*w) =
      (data i).read r % 2^(8*w) := by
  rw [ports,Word.bits_cast,BitVec.toNat_cast,← blockAt_toNat,Word.blockAt_collect _ _ _ hi,
    NatWire.bits_low,BitVec.toNat_ofNat]

theorem ports_eq (data : Bus C) (f : Words) (r : C.Input)
    (eq : ∀ i < n, (data i).read r = f i) :
    (ports w n data).bits r = ReplyCodec.read (w*n) (Buffer.mk w n f).encode := by
  apply block_ext
  intro j hj
  have hw : 0 < w := Nat.pos_of_ne_zero (by intro e; simp [e] at hj)
  have h : j/w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [Nat.mul_comm])
  have hl := Nat.mod_lt j hw
  apply BitVec.eq_of_toNat_eq
  erw [blockAt_toNat,blockAt_toNat,ReplyCodec.read_at _ hj]
  have byte := Buffer.byte (v:=⟨w,n,f⟩) h hl
  dsimp only [Buffer.get] at byte
  rw [Nat.div_add_mod] at byte
  rw [byte,← eq _ h]
  have full := ports_at (w:=w) data r _ h
  rw [Nat.mul_assoc] at full
  have part := PtxSym.Block.Word.subword hl full
  rw [Nat.div_add_mod] at part
  exact part

def reply (w n : ℕ) (data : Bus C) (status : NatWire C := .lit 0) :
    Word C (32+8*(w*n)) := (status.low 32).cat (ports w n data)

theorem ports_work (w n : ℕ) (data : Bus C) :
    (ports w n data).net.schedule.count =
      ∑ i ∈ Finset.range n, (data i).wire.net.schedule.count := by
  simp only [ports,Word.cast_work,Word.collectBlocks_work,NatWire.low,Word.slice_work]

theorem output_work (w n : ℕ) (data : Bus C) :
    (reply w n data).net.schedule.count =
      ∑ i ∈ Finset.range n, (data i).wire.net.schedule.count := by
  simp only [reply,Word.cat_work,ports_work,NatWire.low,Word.slice_work,NatWire.lit,
    NatWire.ofWord,Word.constant_work,Nat.zero_add]

theorem reply_eq (data : Bus C) (status : NatWire C) (r : C.Input) (f : Words) (st : UInt32)
    (ok : status.read r = st.toNat) (eq : ∀ i < n, (data i).read r = f i) :
    (reply w n data status).bits r =
      ReplyCodec.join (w*n) (.single st (Buffer.mk w n f).encode) := by
  rw [reply,Word.bits_cat,NatWire.bits_low,ports_eq data f r eq,ok,
    ← UInt32.toNat_toBitVec,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rfl

theorem output_eq (data : Bus C) (r : C.Input) (f : Words)
    (eq : ∀ i < n, (data i).read r = f i) :
    (reply w n data).bits r = ReplyCodec.join (w*n) (.single 0 (Buffer.mk w n f).encode) :=
  reply_eq data _ r f 0 (NatWire.read_lit ..) eq

/-- A selector over a public array of length n. The tree has fewer than
twice as many leaves as array elements for n positive. -/
def gather (n w : ℕ) (i : NatWire C) (data : Bus C) : NatWire C :=
  NatWire.ofWord (Word.readOrZero n w i.wire (Word.collectBlocks (fun j ↦ (data j).low w) n))

theorem read_gather (n w : ℕ) (i : NatWire C) (data : Bus C) (r : C.Input) :
    (gather n w i data).read r =
      if i.read r < n then (data (i.read r)).read r % 2^w else 0 := by
  rw [gather,NatWire.read_ofWord,Word.bits_readOrZero]
  change (if i.read r < n then blockAt w _ (i.read r) else _).toNat = _
  split
  · rename_i h
    rw [Word.blockAt_collect _ _ _ h,NatWire.bits_low,BitVec.toNat_ofNat]
  · rfl

end Network

end SigabaNeo.Lattices.GPU.Runtime
