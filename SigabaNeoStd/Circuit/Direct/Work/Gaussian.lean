import SigabaNeoStd.Circuit.Direct.Work.Ring
import SigabaNeoStd.Circuit.Direct.Gaussian

/-!
# Installed NANDs for the fixed-tape scalar Gaussian sampler

Each triple uses three comparisons and two AND gates. The parity fold
uses one NAND per triple. Selection includes every candidate even when
the first one succeeds. Both signs share one reduction of the magnitude.
-/

namespace SigabaNeo.Circuit.Direct

def Cost.gaussian {α : Type} [Add α] [Mul α] [∀ i : ℕ, OfNat α i]
    (n k pred x : α) :=
  let m := x*x + 2*x
  let test := 4*x * (30*(2*x) + 17) + 4*x
  let pick := 8*x*x * (x*test + x*2 + (1+m)*4)
  n * (pick + (Cost.remainder m k + Cost.signed k pred))

namespace Block

private theorem gaussStep_work (h : ℕ) : (gaussStep h).work = 30*h + 17 := by
  simp only [gaussStep, band_work, via_work, seq_work, wire_work, lt_work]
  omega

theorem sampleGaussian_work (n : ℕ) {k : ℕ} (hk : 0 < k) (x : ℕ) :
    (sampleGaussian n k x).work = Cost.gaussian n k (k-1) x := by
  have hn : nand.work = 1 := rfl
  simp only [sampleGaussian, gaussPick, gaussChoose, gaussAccept, gaussTest,
    gaussResidue, gaussStep_work, gaussMagnitude, batch_work, fold_work, constant_work,
    seq_work, pair_work, wire_work, wires_work, bind_work, binary_work, all_work, mux_work,
    rem_work, minusQ_work hk, hn, Nat.zero_add, Nat.add_zero, Nat.mul_one,
    Cost.gaussian, Cost.remainder, Cost.signed]

end Block
end SigabaNeo.Circuit.Direct
