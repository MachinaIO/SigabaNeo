import SigabaNeoStd.Lattices.GPU.Runtime.LanesCircuit
import SigabaNeoStd.Lattices.GPU.Runtime.Signed
import SigabaNeoStd.Lattices.GPU.Runtime.Multiword

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

/-! Bit routing for positional inputs and modular reduction of both signed formats. -/
namespace Network
variable {C : Context}
open NatWire
local notation "B" => (2^64 : ℕ)

def assemble (w n : ℕ) (x : Bus C) : NatWire C :=
  ofWord (Word.collectBlocks (fun i ↦ (x i).low w) n)

theorem read_assemble (w n : ℕ) (x : Bus C) (r : C.Input) :
    (assemble w n x).read r = Digits.pack (2^w) n (fun i ↦ (x i).read r % 2^w) := by
  unfold assemble Digits.pack
  induction n with
  | zero => simp [Word.collectBlocks]
  | succ n ih =>
    rw [read_ofWord,Word.collectBlocks,Word.bits_cast,BitVec.toNat_cast,Word.bits_cat,
      BitVec.toNat_append_eq_mul_add,bits_low,BitVec.toNat_ofNat,Finset.sum_range_succ,
      Nat.add_comm,← ih,pow_mul]
    rfl

/-- Bind the magnitude residue before the sign selector. Only one copy
of the division is present, even for a long sign-and-magnitude input. -/
def applySign (positive : Flag C) (mag : NatWire C) (q : ℕ) : NatWire C :=
  mag.share (bit positive) fun a p ↦
    mux (p.eq (lit 1)) a (((lit q).sub a).rem q)

theorem read_applySign (positive : Flag C) (mag : NatWire C) (q : ℕ) (r : C.Input) :
    (applySign positive mag q).read r =
      if positive.test r then mag.read r else (q - mag.read r) % q := by
  apply read_share
  intro D s a p ha hp
  rw [read_mux,test_eq,read_rem,read_sub,hp,ha,read_bit,read_lit,read_lit]
  cases positive.test r <;> rfl

private def nonnegative (x : NatWire C) := ((x.low 64).pin 63).inv

private theorem test_nonnegative (x : NatWire C) (r : C.Input) :
    (nonnegative x).test r = decide (x.read r%B < 2^63) := by
  rw [nonnegative,Flag.test_inv,Word.test_pin,bits_low,BitVec.toNat_ofNat,Bool.eq_iff_iff]
  simp only [← decide_not,decide_eq_true_eq]
  omega

def signed (x : NatWire C) (q : ℕ) : NatWire C :=
  let a := x.clip 64
  let pos := nonnegative x
  applySign pos ((mux pos a ((lit B).sub a)).rem q) q

theorem read_signed (x : NatWire C) (q : ℕ) (r : C.Input) :
    (signed x q).read r = Reduction.signed (x.read r) q := by
  simp only [signed,read_applySign,read_rem,read_mux,test_nonnegative,read_clip,read_lit,read_sub,
    decide_eq_true_eq,Reduction.signed,Lachesis.toInt]
  change (if x.read r%B < 2^63 then _ else _) =
    ((if x.read r%B < 2^63 then ((x.read r%B:ℕ) : ℤ) else ↑(x.read r%B)-2^64) % (q:ℤ)).toNat
  split
  · rw [← Int.natCast_emod,Int.toNat_natCast]
  · have h := Nat.mod_lt (x.read r) (show 0 < B by decide)
    by_cases hq : q = 0
    · subst q; simp; omega
    have v := Nat.mod_lt (B-x.read r%B) (Nat.pos_of_ne_zero hq)
    rw [show (↑(x.read r%B):ℤ)-2^64 = 0-↑(B-x.read r%B) by omega,← Int.sub_emod_emod,
      ← Int.natCast_emod,← Int.add_emod_right,
      show (0:ℤ)-↑((B-x.read r%B)%q)+q = ↑(q-(B-x.read r%B)%q) by omega,
      ← Int.natCast_emod,Int.toNat_natCast]

/-- Fold high words first, keeping only a residue between steps.
For a positive modulus the register holds at most one digit and a residue. -/
private def reduceWords (x : Bus C) (start q : ℕ) : ℕ → NatWire C → NatWire C
  | 0, a => a
  | j+1, a =>
    let pair := a.wire.cat ((x (start+(j+1))).low 64)
    reduceWords x start q j ((ofWord pair).rem q)

private theorem read_reduceWords (x : Bus C) (start q count size : ℕ) (r : C.Input)
    (a : NatWire C) (ha : a.read r % q = a.read r) :
    (reduceWords x start q count a).read r =
      Multiword.accumulate ⟨8,size,values x r⟩ start q count (a.read r) := by
  induction count generalizing a with
  | zero => simp [reduceWords,Multiword.accumulate,Multiword.magnitude,Digits.pack,ha]
  | succ j ih =>
    rw [reduceWords,ih _ (by rw [read_rem,Nat.mod_mod]),← Multiword.consume,
      read_rem,read_ofWord,Word.bits_cat,BitVec.toNat_append_eq_mul_add,bits_low,
      BitVec.toNat_ofNat]
    rfl

def integer (x : Bus C) (start count q : ℕ) : NatWire C :=
  let a := reduceWords x start q count (ofWord (.constant 0 0))
  applySign ((load x 8 start).eq (lit 0)) a q

theorem read_integer (x : Bus C) (start count q size : ℕ) (r : C.Input) :
    (integer x start count q).read r =
      Multiword.residue ⟨8,size,values x r⟩ start count q := by
  have zero : (ofWord (Word.constant 0 0)).read r = 0 := by simp
  rw [integer,read_applySign,read_reduceWords x start q count size _ _ (by rw [zero,Nat.zero_mod]),
    zero,Multiword.begin_eq,test_eq,read_load,read_lit]
  simp only [decide_eq_true_eq]
  rfl

end Network

end SigabaNeo.Lattices.GPU.Runtime
