import PE.ExpLUT.Practical.CircuitKeyIndexedLaw

/-! Candidate costs are quadratic in the bit lengths of the step
and cutoff. Retry counts multiply the entire charged candidate cost. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet
open EncNet Net RingNet SigabaNeo SigabaNeo.Encode CoinLoader.Gates FinitePE
open CDT.Moving SpectralSampler PreimageSampling
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Bounds
variable {d : ℕ} {K M F : ℕ → ℕ}
local notation "cn" => PolyCost.const

open Indexed
variable {B : ℕ → Extension.Profile} {R : ℕ → ℕ}
variable {A : ℕ → Params} (H : ∀ i, FinitePE.Fits (A i)) (k : PolyCost K d)
  (t : PolyCost (fun i => (A i).tMax) d)

variable (s : PolyCost (fun i => span (B i)) d) (r : PolyCost R d)

theorem spanPoly (u : PolyCost (fun i => (B i).step.size) d)
    (v : PolyCost (fun i => (B i).cutoff.size) d) : PolyCost (fun i => span (B i)) d := by
  have a : PolyCost (fun i => (48*(B i).step+1).size) d := by
    apply (u.add (cn 6)).weaken (b := d) (by simp) |>.mono
    intro i
    apply Nat.size_le.mpr
    rw [pow_add]
    have h : (B i).step < 2^(B i).step.size := Nat.size_le.mp le_rfl
    omega
  exact (((cn 64).add a).add v).weaken (by simp)

include H
theorem tape {g : ℕ → ℕ} (u : PolyCost g d) (v : PolyCost R d) :
    PolyCost (fun i => Extension.tapeBits (Extension.slots (A i)) (g i) (R i)) d :=
  (((v.add (cn 1)).mul ((lengths H).1.mul (cn Extension.width))).add u).weaken (by simp)

include s in
theorem slot : PolyCost (fun i => slotCost (A i) (span (B i))) (2*d) := by
  have h := dimensions H
  have w := ((cn 64).mul h.limbs).weaken (b := d) (by simp)
  have a := (s.add (cn 1)).weaken (b := d) (by simp)
  have b := a.add (cn 129)
  have sign := (a.mul (cn 3)).add (a.mul (cn 3))
  have m := (cn 47).mul ((cn (64*4)).add (s.mul (cn 3)))
  have mag := (m.add (cn (64*modStep 64))).add (a.mul (cn 5))
  have mass := (((b.mul ((b.add b).mul (cn 8))).add (cn (70*CDT.fCost))).add
    (b.mul (cn 4))).add (cn (64*3))
  have weight := (a.mul (b.mul (cn 8))).add mass
  have accept := ((weight.add (cn (scan 47 64))).add (cn (64*(128*8)))).add (cn (128*4))
  have triple := mag.add (((cn (scan 47 1)).add sign).add accept)
  have first := (cn 128).mul ((triple.add (cn 1)).add sign)
  have c := a.add (cn 1)
  have cut := ((c.mul (cn 5)).add (c.mul (cn 4))).add (cn 1)
  exact ((first.add (cut.add ((cn 0).add (cast a w)))).add (cn 1)).weaken (by simp; omega)

include s in
theorem extensionWork {e : ℕ} (v : PolyCost R e) :
    PolyCost (fun i => Indexed.extCost (A i) (span (B i)) (R i)) (e+2*d) := by
  have w := (cn 64).mul (dimensions H).limbs
  have b := ((slot H s).add (cn 1)).add (w.mul (cn 3))
  exact (polyRows (lengths H).1 ((v.add (cn 1)).mul b)).weaken (by simp)

include k t r in
theorem retryRows : PolyCost (fun i => Retry.rowCost (A i) (K i) (R i)) (4*d) := by
  have h := dimensions H
  have w := (cn 64).mul h.limbs
  have m := h.n.mul (w.mul (cn 3))
  have j := (h.left.mul m).add (h.tau.mul m)
  have test := ((column H k).add (checks H (h.left.add h.tau))).add (cn 1)
  have read := r.mul ((test.add (cn 1)).add j)
  exact ((eval H t).add (polyRows h.W ((ring H).2.2.1.add read))).weaken (by simp; omega)

variable {P : ∀ i, Profile (A i)} {f : ℕ → BlockSampler.Factors}
    (L : ∀ i, Limits (P i) (K i)) (W : ∀ i, WideEnough (A i) (K i))
    (z : ∀ i, BlockSampler.Initialized (P i) (f i))

include k t r s L W z
theorem indexedFamily :
    Family H (fun i => Extension.allocated (A i) (R i))
      (fun i => Indexed.work (A i) (K i) (B i) (R i))
      (fun i => run (H i) (z i) (B i) (R i)) (3*d) := by
  have g := (dimensions H).W.mul (lengths H).2.1
  have a := tape H (g.weaken (Nat.zero_le d)) r
  have b := ((anchors H k t).add (checked H)).add (cn 1)
  have u := ((extensionWork H s r).add b).add (cn 1)
  exact family H t (by omega) (a.weaken (by omega)) (u.weaken (by simp; omega))
    fun i => indexedBody (H i) (L i) (W i) (z i) (B i) (R i)

theorem retryFamily :
    Family H (fun i => ColumnRetry.allocation (A i) (R i))
      (fun i => retryWork (A i) (K i) (B i) (R i))
      (fun i => retryRun (H i) (z i) (B i) (R i)) (4*d) := by
  have g := (dimensions H).W.mul (r.mul (lengths H).2.1)
  have a := tape H (g.weaken (b := d) (by simp)) ((cn 4).weaken (Nat.zero_le d))
  have b := ((retryRows H k t r).add (checked H)).add (cn 1)
  have u := ((extensionWork H s (cn 4)).add b).add (cn 1)
  exact family H t (by omega) (a.weaken (by omega)) (u.weaken (by simp))
    fun i => retryBody (H i) (L i) (W i) (z i) (B i) (R i)

end Bounds

end
end ExpLUTSaved.KeyNet
