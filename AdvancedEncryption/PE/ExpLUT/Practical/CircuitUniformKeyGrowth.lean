import PE.ExpLUT.Practical.CircuitUniformResources

/-! KeyGen size for families in which the schedule may vary with the index.
The degree penalty for whole-column retries applies only when used. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open FinitePE BlockSampler SpectralSampler
open ExpLUTSaved.KeyNet.Bounds
namespace Schedule

def indexedParams : Schedule → Extension.Profile
  | .classical _ => ⟨0,0,0⟩
  | .indexed a _ | .retry a _ => a

def extra : Schedule → ℕ
  | .indexed _ r => r
  | _ => 0

def retries : Schedule → ℕ
  | .retry _ r => r
  | _ => 0

end Schedule

namespace Public
local notation "cn" => PolyCost.const
variable {D : ℕ → Public} (c : ∀ i, (D i).Certificate) {d e : ℕ}

include c in
theorem precision_poly (w : PolyCost (fun i => (D i).data.bits) d) :
    PolyCost (fun i => (D i).data.precision) d := by
  have z : PolyCost (fun i => ExpLUTSaved.KeyNet.profileBits (c i).spec.out) d :=
    w.mono fun i => (c i).matchesData.bits.ge
  exact (publicPoly (fun i => (c i).fits) z).mono fun i => (c i).matchesData.precision.le

variable (w : PolyCost (fun i => (D i).data.bits) d)
  (t : PolyCost (fun i => (D i).p.tMax) d)

include c w t
theorem key_growth
    (s : PolyCost (fun i => (D i).schedule.indexedParams.step.size) d)
    (v : PolyCost (fun i => (D i).schedule.indexedParams.cutoff.size) d)
    (x : PolyCost (fun i => (D i).schedule.extra) d)
    (r : PolyCost (fun i => (D i).schedule.retries) e) (le : e ≤ d) :
    Image.Growth (images c .keyGen) (3*d+e) := by
  let H := fun i => (c i).fits
  let A := fun i => (D i).p
  let K := fun i => (D i).data.precision
  let B := fun i => (D i).schedule.indexedParams
  let X := fun i => (D i).schedule.extra
  let R := fun i => (D i).schedule.retries
  have k := precision_poly c w
  have a := spanPoly s v
  have u := dimensions H
  have L := lengths H
  have y := tape H ((u.W.mul L.2.1).weaken (Nat.zero_le d)) x
  have j := tape H ((u.W.mul (r.mul L.2.1)).weaken (b := d) (by simp; omega))
    ((cn 4).weaken (Nat.zero_le d))
  have body0 := body H k t
    (fun i => (KeyNet.widths (H i) ((D i).init (c i))).1) (fun i => (D i).weights)
  have body1 := ((extensionWork H a x).add (((anchors H k t).add (checked H)).add (cn 1))).add (cn 1)
  have rr : PolyCost (fun i => ExpLUTSaved.KeyNet.Retry.rowCost (A i) (K i) (R i)) (3*d+e) := by
    have m := u.n.mul (((cn 64).mul u.limbs).mul (cn 3))
    have j' := (u.left.mul m).add (u.tau.mul m)
    have test := ((column H k).add (checks H (u.left.add u.tau))).add (cn 1)
    have read := r.mul ((test.add (cn 1)).add j')
    exact ((ExpLUTSaved.KeyNet.Bounds.eval H t).add
      (polyRows u.W ((ring H).2.2.1.add read))).weaken (by simp; omega)
  have body2 := ((extensionWork H a (cn 4)).add
    ((rr.add (checked H)).add (cn 1))).add (cn 1)
  have parserB := parser H t
  have b0 : PolyCost (fun i => ExpLUTSaved.KeyNet.work (H i)
      (ExpLUTSaved.KeyNet.bodyCost (A i) (K i) (D i).weights)) (3*d+e) :=
    ((parserB.add body0).add (cn 1)).weaken (by simp)
  have b1 : PolyCost (fun i => ExpLUTSaved.KeyNet.work (H i)
      (ExpLUTSaved.KeyNet.Indexed.work (A i) (K i) (B i) (X i))) (3*d+e) :=
    ((parserB.add body1).add (cn 1)).weaken (by simp; omega)
  have b2 : PolyCost (fun i => ExpLUTSaved.KeyNet.work (H i)
      (ExpLUTSaved.KeyNet.Indexed.retryWork (A i) (K i) (B i) (R i))) (3*d+e) :=
    ((parserB.add body2).add (cn 1)).weaken (by simp; omega)
  apply Image.growth (fun i => (D i).key_correct (c i))
  · apply (((L.2.2.max y).max j).weaken (b := 3*d+e) (by simp; omega)).mono
    intro i
    unfold keyImage
    dsimp only [X,R]
    cases (D i).schedule with
    | classical _ => exact (le_max_left _ _).trans (le_max_left _ _)
    | indexed _ _ => exact (le_max_right _ _).trans (le_max_left _ _)
    | retry _ _ => exact le_max_right _ _
  · apply ((inputPoly H t).weaken (b := 3*d+e) (by omega)).mono
    intro i
    unfold keyImage
    cases (D i).schedule <;> exact le_rfl
  · apply ((b0.max b1).max b2).weaken (b := 3*d+e) (by simp) |>.mono
    intro i
    unfold keyImage weights
    dsimp only [X,B,R]
    cases (D i).schedule with
    | classical _ => exact (le_max_left _ _).trans (le_max_left _ _)
    | indexed _ _ => exact (le_max_right _ _).trans (le_max_left _ _)
    | retry _ _ => exact le_max_right _ _
  · apply ((outputPoly H).weaken (b := 3*d+e) (Nat.zero_le _)).mono
    intro i
    unfold target
    cases (D i).schedule <;> exact le_rfl

end Public
end ExpLUTSaved.Uniform
