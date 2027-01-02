import SigabaNeoStd.Circuit.IntegerWire
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormConvert
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Signed
import SigabaNeoStd.GPU.PTX.Block.Quotient

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Scratch
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Shape PtxSym.Block.Scalar.IntOp

variable {C : Context}

def centered (x : NatWire C) :=
  let sign := (NatWire.lit (main/2)).lt x
  IntWire.signed 32 ((IntWire.lift x).sub
    (IntWire.mux sign (.const main) (.const 0)) |>.unsigned 32)

theorem signed_eq (w : ℕ) (x : NatWire C) (r : C.Input) :
    (IntWire.signed w x).read r = Lachesis.toInt w (x.read r) :=
  IntWire.read_signed ..

@[simp] theorem centered_eq (x : NatWire C) (r : C.Input) :
    (centered x).read r = Recovery.centered (x.read r) := by
  simp only [centered,signed_eq,IntWire.read_unsigned,IntWire.read_sub,IntWire.read_lift,
    IntWire.read_mux,test_lt,read_lit,decide_eq_true_eq,IntWire.read_const]
  rfl

def reconstruct (a b : NatWire C) :=
  let c := (((a.add (lit (aux+2^32))).sub b).clip 32)
  a.add ((((lit 9).mul c).rem aux).mul (lit main))

theorem reconstruct_eq (a b : NatWire C) (r : C.Input) :
    (reconstruct a b).read r = Recovery.reconstruct (a.read r) (b.read r) := by
  simp only [reconstruct,read_add,read_mul,read_lit,read_rem,read_clip,read_sub,
    Recovery.reconstruct,Nat.add_assoc]
  rw [Nat.mul_comm main]

def recover (a b : NatWire C) : IntWire C :=
  let p := main*aux
  ⟨(reconstruct a b).share (.lit p) fun x t ↦ mux ((lit (p/2)).lt x) x (x.add t),p⟩

@[simp] theorem recover_eq (a b : NatWire C) (r : C.Input) :
    (recover a b).read r = Recovery.recover (a.read r) (b.read r) := by
  let p := main*aux
  let z := Recovery.reconstruct (a.read r) (b.read r)
  have h : (recover a b).data.read r = if p/2 < z then z else z+p := by
    apply read_share
    intro D s x t hx ht
    simp only [read_mux,test_lt,read_lit,read_add,hx,ht,reconstruct_eq,
      decide_eq_true_eq,z,p]
  rw [IntWire.read,h,Recovery.recover]
  change ((if p/2 < z then z else z+p:ℕ):ℤ) - p =
    if p/2 < z then (z:ℤ)-p else z
  split <;> omega

/-- Signed correction of the low 32-bit word, including malformed residues. -/
def adjust (p : ℕ) (x : NatWire C) :=
  (x.clip 32).share (.lit p) fun a b ↦
    mux (a.lt (lit (2^31))) a ((b.add a).clip 32)

@[simp] theorem adjust_eq (p : ℕ) (x : NatWire C) (r : C.Input) :
    (adjust p x).read r = corrected p (x.read r) := by
  apply read_share
  intro D s a b ha hb
  simp only [read_mux,test_lt,read_lit,read_clip,read_add,ha,hb,decide_eq_true_eq,corrected]

def normalize (a : IntWire C) := adjust aux (a.unsigned 64)

@[simp] theorem normalize_eq (a : IntWire C) (r : C.Input) :
    (normalize a).read r = Sum.Norm.normalize (a.read r) := by
  rw [normalize,adjust_eq,IntWire.read_unsigned,← addSign_eq (show aux < 2^32 by decide)]
  rfl

def residue (p : ℕ) (x : NatWire C) :=
  let sign := (x.lt (.lit (2^63))).inv
  let a := (mux sign ((lit (2^64)).sub x) x).rem p
  a.share (bit sign) fun z b ↦
    mux ((b.eq (.lit 1)).and (z.eq (lit 0)).inv) ((lit p).sub z) z

@[simp] theorem residue_eq (p : ℕ) (x : NatWire C) (r : C.Input) :
    (residue p x).read r = Signed.residue p (x.read r) := by
  apply read_share
  intro D s z b hz hb
  have ht : z.read s = Signed.magnitude (x.read r) % p := by
    simp only [hz,read_rem,read_mux,Flag.test_inv,test_lt,read_lit,read_sub,
      Bool.not_eq_true',decide_eq_false_iff_not,Signed.magnitude]
    split_ifs <;> rfl
  simp only [read_mux,Flag.test_and,Flag.test_inv,NatWire.test_eq,ht,hb,read_bit,test_lt,
    read_lit,read_sub,Signed.residue,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not,Bool.toNat_eq_one,not_lt]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Scratch
