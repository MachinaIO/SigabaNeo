import SigabaNeoStd.Lattices.GPU.Runtime.Network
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

def signed (x : NatWire C) (q : ℕ) : NatWire C :=
  let a := x.clip 64
  mux (a.lt (lit (2^63))) (a.rem q) (((lit q).sub (((lit B).sub a).rem q)).rem q)

theorem read_signed (x : NatWire C) (q : ℕ) (r : C.Input) :
    (signed x q).read r = Reduction.signed (x.read r) q := by
  simp only [signed,read_mux,test_lt,read_clip,read_lit,read_rem,read_sub,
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

def integer (x : Bus C) (start count q : ℕ) : NatWire C :=
  let a := (assemble 64 count (fun j ↦ x (start+(j+1)))).rem q
  mux ((load x 8 start).eq (lit 0)) a (((lit q).sub a).rem q)

theorem read_integer (x : Bus C) (start count q size : ℕ) (r : C.Input) :
    (integer x start count q).read r =
      Multiword.residue ⟨8,size,values x r⟩ start count q := by
  simp only [integer,read_mux,test_eq,read_load,read_lit,read_rem,read_sub,read_assemble,
    decide_eq_true_eq,Multiword.residue,Multiword.finish,Multiword.magnitude,
    Buffer.get,values]
  rfl

end Network

end SigabaNeo.Lattices.GPU.Runtime
