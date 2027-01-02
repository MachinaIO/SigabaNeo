import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SumWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Product128
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RowEnergy

/-! # Recovery, magnitude and auxiliary-plane normalization -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def magnitude (u : ℕ) := AluOp.apply (.max 64 true) [u,AluOp.apply (.neg 64) [u]]

theorem magnitude_eq {a : ℤ} (ha : |a| < 2^63) : magnitude (lo a) = lo |a| := by
  have neg : ofInt 64 (-(lo a:ℤ)) = lo (-a) := by
    unfold ofInt lo
    omega
  change (if Cmp.gt.on 64 true (ofInt 64 (-(lo a:ℤ))) (lo a) then
    ofInt 64 (-(lo a:ℤ))%2^64 else lo a%2^64) = _
  rw [neg,Nat.mod_eq_of_lt (lo_lt _),Nat.mod_eq_of_lt (lo_lt _)]
  simp only [Cmp.on,ite_true,Cmp.test,signed_lo ha,signed_lo (a:=-a) (by rwa [abs_neg]),
    decide_eq_true_eq]
  split
  · rw [abs_of_neg (by omega : a < 0)]
  · rw [abs_of_nonneg (by omega : 0 ≤ a)]

def normalize (a : ℤ) :=
  let x := IntOp.narrow (lo a)
  let mask := AluOp.apply (.shr 32 true) [x,31]
  ((mask &&& 1811939329)%2^32+x)%2^32

def value (s : Shape) (f g : ℕ → ℕ) (i : ℕ) :=
  if s.wideGram then recover (f i) (g i) else centered (g i)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
