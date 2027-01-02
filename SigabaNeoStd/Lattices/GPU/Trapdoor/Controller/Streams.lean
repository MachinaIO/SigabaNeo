import SigabaNeoStd.GPU.CoinTape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Pool
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Bank

/-! # Byte streams, fresh coin windows and host-visible records -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

/-- One fixed stream per call. A rejected proposal leaves the unused
suffix of its own budget inaccessible to later requests. -/
abbrev Stream := ℕ → Fin 256

def stream (b : ByteArray) : Stream := fun j =>
  ⟨(b.data.getD j 0).toNat,(b.data.getD j 0).toNat_lt⟩

def bytes {n : ℕ} (x : BitVec n) : Stream :=
  fun i => ⟨x.toNat / 2^(8*i) % 256,Nat.mod_lt _ (by decide)⟩

theorem stream_tape {n : ℕ} (r : BitVec (8*n)) : stream (tapeBytes r.toFin) = bytes r := by
  funext i
  apply Fin.ext
  by_cases hi : i < n
  · exact tapeBytes_get _ i hi
  · have size : (tapeBytes r.toFin).data.size = n := tapeBytes_size _
    have le := r.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left 8 (Nat.le_of_not_lt hi)))
    simp [stream,bytes,Array.getD,size,hi,Nat.div_eq_of_lt le]

namespace Bank

def fill (B : Bank) (k start n : ℕ) (x : Fin 256) : Bank :=
  fun a j => if a = k ∧ start ≤ j ∧ j < start+n then x else B a j

def load (B : Bank) (coins : Stream) (start n : ℕ) : Bank :=
  fun a j => if a = 4 ∧ j < 8*n then coins (8*start+j) else B a j

def burn (B : Bank) (n : ℕ) := fill B 4 0 (8*n) 255

def raw (B : Bank) (k n : ℕ) : BitVec (8*n) := BitVec.ofNat _ (word B k 0 n)

theorem raw_read (B : Bank) (k n : ℕ) (j : ℕ) (hj : j < n) :
    bytes (B.raw k n) j = B k j := by
  apply Fin.ext
  change (B.raw k n).toNat / 2^(8*j) % 2^8 = _
  rw [raw,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (word_lt ..)]
  simp only [word,pack_get,List.getD,List.getElem?_map,List.getElem?_range hj,Option.map_some,
    Option.getD_some,Nat.zero_add,Nat.mod_eq_of_lt (show (B k j).val < 2^8 from (B k j).isLt)]

end Bank

def input (initial : Bank) {s : Shape} (key : BitVec (8*s.keyBytes))
    (target : BitVec (8*s.targetBytes)) : Bank :=
  fun k j => if k = 7 then bytes key j else if k = 8 then bytes target j else initial k j

def keyStart (s : Shape) (initial : Bank) (coins : Stream) :=
  (initial.fill 6 s.bound 16 0).load coins 0 s.keyWords

def drawStart (s : Shape) (B : Bank) (coins : Stream) (i : ℕ) :=
  (B.fill 3 s.drawStatus 16 0).load coins (i*s.perturbWords) s.perturbWords

def onlineStart (s : Shape) (B : Bank) (coins : Stream) :=
  (B.fill 6 s.outStatus 8 0).load coins (s.sampling.proposals*s.perturbWords) s.onlineWords

/-- If no online stage ran, both device fields are overwritten even
though the host still reports the reason sampling stopped. -/
def invalidate (s : Shape) (B : Bank) := (B.fill 6 0 s.outStatus 0).fill 6 s.outStatus 8 255

structure Result (n : ℕ) where
  record : BitVec (8*n)
  status : BitVec 32
  proposals : BitVec 32
  refinements : BitVec 64

/-- The CUDA record occupies the low bytes. The host status and loop
counters are also observable and are part of the joint output. -/
def Result.encode {n : ℕ} (x : Result n) : BitVec (128+8*n) :=
  ((x.refinements ++ x.proposals) ++ x.status) ++ x.record

private theorem join_eq {m n : ℕ} {a c : BitVec m} {b d : BitVec n} :
    a ++ b = c ++ d ↔ a = c ∧ b = d := by
  constructor
  · intro e
    have h : b = d := by
      simpa only [BitVec.setWidth_append_eq_right] using congrArg (BitVec.setWidth n) e
    subst d
    exact ⟨(BitVec.append_left_inj b).mp e,rfl⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem Result.encode_injective {n : ℕ} : Function.Injective (Result.encode (n:=n)) := by
  rintro ⟨a,b,c,d⟩ ⟨x,y,z,w⟩ e
  simp only [encode,join_eq] at e
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := e
  rfl

def keyResult (s : Shape) (B : Bank) : Result s.keyBytes :=
  let st := Bank.word B 6 s.keyStatus 4
  let C := if st = 2^16 then B.fill 6 s.keyStatus 4 255 else B
  ⟨C.raw 6 s.keyBytes,BitVec.ofNat 32 st,0,0⟩

def sampleResult (s : Shape) (B : Bank) (st attempts rounds : ℕ) : Result s.outBytes :=
  ⟨B.raw 6 s.outBytes,BitVec.ofNat 32 st,BitVec.ofNat 32 attempts,BitVec.ofNat 64 rounds⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
