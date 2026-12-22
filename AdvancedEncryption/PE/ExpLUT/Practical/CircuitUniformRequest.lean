import PE.ExpLUT.Practical.CircuitUniformFees

/-! Growth of the prepared request on arbitrary public sequences. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open FinitePE BlockSampler ExpLUTSaved.KeyNet.Bounds
open Batch Batch.Macro
namespace Public
local notation "cn" => PolyCost.const
variable {D : ℕ → Public} (c : ∀ i, (D i).Certificate) {d e : ℕ}

theorem key_length (w : PolyCost (fun i => (D i).data.bits) d)
    (t : PolyCost (fun i => (D i).p.tMax) d)
    (s : PolyCost (fun i => (D i).schedule.indexedParams.step.size) d)
    (v : PolyCost (fun i => (D i).schedule.indexedParams.cutoff.size) d)
    (x : PolyCost (fun i => (D i).schedule.extra) e)
    (r : PolyCost (fun i => (D i).schedule.retries) e) :
    PolyCost (fun i => ((D i).request (c i) .keyGen).length) (max (6*d) e) := by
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
  have gap := u.W.mul L.2.1
  have y := tape H gap (cn 0)
  have j (l : ℕ) := tape H (u.W.mul ((cn l).mul L.2.1)) (cn 4)
  have body0 := body H k t
    (fun i => (KeyNet.widths (H i) ((D i).init (c i))).1) (fun i => (D i).weights)
  have body1 := ((extensionWork H a (cn 0)).add (((anchors H k t).add (checked H)).add (cn 1))).add (cn 1)
  have test := ((column H k).add (checks H (u.left.add u.tau))).add (cn 1)
  have m := u.n.mul (((cn 64).mul u.limbs).mul (cn 3))
  have mov := (u.left.mul m).add (u.tau.mul m)
  have ev := ExpLUTSaved.KeyNet.Bounds.eval H t
  have rr (l : ℕ) : PolyCost (fun i => ExpLUTSaved.KeyNet.Retry.rowCost (A i) (K i) l) (3*d) := by
    have read := (cn l).mul ((test.add (cn 1)).add mov)
    exact (ev.add (polyRows u.W ((ring H).2.2.1.add read))).weaken (by simp)
  have body2 (l : ℕ) := ((extensionWork H a (cn 4)).add
    (((rr l).add (checked H)).add (cn 1))).add (cn 1)
  have ps := parser H t
  have ip := inputPoly H t
  have op := outputPoly H
  have pt := u.W.mul ((((ring H).2.2.1.add test).add (cn 1)).add (cn 1))
  have pz := ((ps.add (extensionWork H a (cn 4))).add ev).add pt
  have pi := L.1.mul (ExpLUTSaved.KeyNet.Bounds.slot H a)
  have cl : PolyCost (fun i => cSize (H i) (D i).weights (K i)) (3*d) :=
    ((((L.2.2.add ip).add ((ps.add body0).add (cn 1))).add op).add (cn 1)).weaken (by simp; omega)
  have il : PolyCost (fun i => iSize (H i) (B i) (K i)) (3*d) :=
    ((((((y.add (L.1.mul (cn Extension.width))).add ip).add pi).add
      ((ps.add body1).add (cn 1))).add op).add (cn 1)).weaken (by simp; omega)
  have rl : PolyCost (fun i => rSize (H i) (B i) (K i)) (3*d) :=
    (((((((j 1).add gap).add ip).add pz).add ((ps.add (body2 1)).add (cn 1))).add op).add
      (cn 1)).weaken (by simp; omega)
  have zl : PolyCost (fun i => zSize (H i) (B i) (K i)) (3*d) :=
    (((((j 0).add ip).add ((ps.add (body2 0)).add (cn 1))).add op).add (cn 1)).weaken (by simp; omega)
  have total := (((limit_poly cl (cn 0)).max (limit_poly il x)).max
    (limit_poly zl (cn 0))).max (limit_poly rl (r.sub (fun _ => 1)))
  apply (total.weaken (b := max (6*d) e) (by omega)).mono
  intro i
  unfold request prepare keyCall weights
  dsimp only [B]
  cases (D i).schedule with
  | classical g =>
    exact (cLen (H i) ((D i).init (c i)) (fun i => g[i])).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  | indexed a r =>
    exact (iLen (H i) a ((D i).init (c i)) r).trans
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  | retry a r =>
    simp only [Schedule.indexedParams, Schedule.retries, rowsCall]
    split
    · exact (zLen (H i) a ((D i).init (c i))).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (rLen (H i) a ((D i).init (c i)) _).trans (le_max_right _ _)

end Public
end ExpLUTSaved.Uniform
