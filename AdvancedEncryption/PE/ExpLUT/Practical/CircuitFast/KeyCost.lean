import PE.ExpLUT.Practical.CircuitFast.CenterCost

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {d : ℕ}
open CoinLoader.Gates CDT.Moving
namespace Growth
open Bounds
local notation "cn" => PolyCost.const
variable {K N D U : ℕ → ℕ} {e : ℕ}
open Indexed
variable {B : ℕ → Extension.Profile} {R E : ℕ → ℕ}
  {A : ℕ → Params} (H : ∀ i, FinitePE.Fits (A i)) (w : PolyCost D 0)
  (k : PolyCost K d) (t : PolyCost (fun i => (A i).tMax) d)
  (s : PolyCost (fun i => span (B i)) d) (r : PolyCost R d) (extra : PolyCost E d)
include H w k t r

theorem retryRows : PolyCost (fun i => Fast.rowCost (A i) (K i) (D i) (R i)) (4*d) := by
  have h := dimensions H
  have bit := (cn 64).mul h.limbs
  have m := h.n.mul (bit.mul (cn 3))
  have j := (h.left.mul m).add (h.tau.mul m)
  have test := ((Fast.Growth.column H w k).add (checks H (h.left.add h.tau))).add (cn 1)
  have read := r.mul ((test.add (cn 1)).add j)
  exact ((eval H t).add (polyRows h.W ((ring H).2.2.1.add read))).weaken (by simp; omega)

variable {P : ∀ i, Profile (A i)} {f : ℕ → BlockSampler.Factors}
    (L : ∀ i, Limits (P i) (K i)) (W : ∀ i, WideEnough (A i) (K i))
    (z : ∀ i, BlockSampler.Initialized (P i) (f i))

include s extra L W z in
theorem keyFamily :
    Family H (fun i => bitsNeeded (A i) (R i) (E i))
      (fun i => keyCost (A i) (K i) (D i) (B i) (R i) (E i))
      (fun i => runKey (D i) (z i) (B i) (R i) (E i)) (4*d) := by
  have g := (dimensions H).W.mul (r.mul (lengths H).2.1)
  have a := tape H (g.weaken (b := d) (by simp)) extra
  have b := ((retryRows H w k t r).add (checked H)).add (cn 1)
  have u := ((extensionWork H s extra).add b).add (cn 1)
  exact family H t (by omega) (a.weaken (by omega)) (u.weaken (by simp;omega))
    fun i => fastBody (H i) (L i) (W i) (z i) (D i) (B i) (R i) (E i)

end Growth

end
end ExpLUTSaved.KeyNet.Fast
