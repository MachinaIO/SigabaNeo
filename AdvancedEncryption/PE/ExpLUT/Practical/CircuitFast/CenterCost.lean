import PE.ExpLUT.Practical.CircuitFast.Levels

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
variable {A : ℕ → Params} (H : ∀ i, FinitePE.Fits (A i)) (w : PolyCost D 0) (k : PolyCost K d)
include H w k
theorem centers :
    PolyCost (fun i => centerCost (A i) (K i) (D i)) (3*d) ∧
    PolyCost (fun i => centerWidth (A i) (K i) (D i)) d := by
  have h := dimensions H
  have z := cn 0
  have one := cn 1
  have c := cn 64
  obtain ⟨emb,em⟩ := forward H w k
  have prod := ((em.add em).add one).weaken (b := d) (by simp)
  have cov := (prod.add h.tau).weaken (b := d) (by simp)
  have tw := times em em
  have corr := sum h.tau prod ((z.add z).add tw)
  have mat := (z.add ((corr.add z).add (scale cov k))).add
    (plus k ((cov.add k).weaken (b := d) (by simp)))
  have pow := boundedCases h.left (fun j _ => 3^j) (fun _ => cn _)
  have matW := (k.max (cov.add k)).add one
  have cap : PolyCost (fun i => capacity (A i) (K i) (D i)) d :=
    (pow.mul (matW.add (cn 65))).weaken (by simp)
  have offline := ((h.tau.mul (h.left.mul emb)).add (h.left.mul (h.left.mul mat))).add
    (factors cap h.left)
  have cross := ((sum h.tau prod ((emb.add emb).add tw)).add z).add (scale cov k)
  have div := (c.add cap).weaken (b := d) (by simp)
  have rt := (div.add div).weaken (b := d) (by simp)
  have rc := (z.add (root cap)).add (scale div div)
  have f := ((rt.add em).add one).weaken (b := d) (by simp)
  have term := sum h.left f ((rc.add emb).add (times rt em))
  have upper := (cross.add term).add
    (plus ((cov.add k).weaken (b := d) (by simp)) ((f.add h.left).weaken (b := d) (by simp)))
  have lower := (emb.add z).add (scale em k)
  have tr := (offline.add upper).add lower
  have wt := ((((cov.add k).max (f.add h.left)).add one).max (em.add k)).weaken (b := d) (by simp)
  obtain ⟨run,inv⟩ := fft h.n w wt (tr.weaken (by simp; omega))
  have twid := (twiddle h.n w).weaken (Nat.zero_le d)
  have wd := (((inv.add twid).add one).add h.n).weaken (b := d) (by simp)
  exact ⟨(((run.add z).add (times inv twid)).add (quo wd)).weaken (by simp),wd⟩

theorem perturb : PolyCost (fun i => perturbCost (A i) (K i) (D i)) (3*d) := by
  have h := dimensions H
  have z := cn 0
  have sm := ((cn 64).mul h.limbs).weaken (b := d) (by simp)
  have c := centers H w k
  have x := sample k (z.weaken (Nat.zero_le d))
  have y := sample k c.2
  have seed := polyRows ((h.left.add h.tau).mul h.n) (x.1.add (z.add (cast x.2 k)))
  have count : PolyCost (fun i => Fintype.card (Coordinate (A i))) 0 := by
    simp only [Coordinate,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    exact (h.left.add h.tau).mul h.n
  have rnd := polyRows count (c.1.add (y.1.add (z.add (cast y.2 sm))))
  exact ((seed.add rnd).add (cn 1)).weaken (by simp)

theorem column : PolyCost (fun i => columnCost (A i) (K i) (D i)) (3*d) := by
  have a := ring H
  have b := gpv H k
  exact (((perturb H w k).add (a.1.add (b.1.add (b.2.add a.2.1)))).add (cn 1)).weaken
    (by simp)

end Growth

end
end ExpLUTSaved.KeyNet.Fast
