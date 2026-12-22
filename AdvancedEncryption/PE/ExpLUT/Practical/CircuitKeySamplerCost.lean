import PE.ExpLUT.Practical.CircuitKeyArithmeticCost

/-! Resource accounting through the entire dynamic table and spectral
sampler. All segment sizes count the 128 physically allocated attempts. -/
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

variable {A : ℕ → Params} (H : ∀ i, FinitePE.Fits (A i)) (k : PolyCost K d)

include k
theorem sample (m : PolyCost M d) :
    PolyCost (fun i => sampleK (M i) (K i)) (2*d) ∧ PolyCost (fun i => outK (M i) (K i)) d := by
  have width := k.add (cn 10)
  have bits := width.add (cn 3)
  have w := width.add (cn 65)
  have t := w.add (cn 129)
  have s := (((sub (cn 65)).add (cn (65*3))).add (w.mul (cn 5))).add
    (w.mul (t.mul (cn 8)))
  have mass := s.add ((((t.mul ((t.add t).mul (cn 8))).add (cn (70*CDT.fCost))).add
    (t.mul (cn 4))).add (cn (64*3)))
  have total := (cn 193).mul (mass.add (cn (72*5)))
  have a := total.add (cn (136*4))
  have table := ((total.add (cn (64*(136*8)))).add
    ((cn ((193+1)*0)).add ((cn 193).mul (a.add (cn (8*3)))))).add
      (((cn (193+1)).mul mass).add ((cn 193).mul (a.add (cn (64*3)))))
  have b := ((((((table.add (width.mul (cn 5))).add mass).add (cn CDT.acceptCost)).add
    (cn (2*3))).add (bits.mul (cn 5))).add (bits.mul (cn 3)))
  have batch := (cn 128).mul ((b.add (bits.mul (cn 4))).add (bits.mul (cn 3)))
  have r := m.add (cn 65)
  have base := (r.mul (cn 5)).add ((sub r).add (sub r))
  have o := r.max bits
  have out := o.add (cn 2)
  have x := out.mul (cn 3)
  have coord := (((((base.add (sub bits)).add (add o)).add (add o)).add
    (add (o.add (cn 1)))).add (x.add x))
  have z := (cn 0).add (cast m ((cn 64).weaken (Nat.zero_le d)))
  exact ⟨(((z.add batch).add (bits.mul (cn 4))).add coord).weaken (by simp; omega),
    out.weaken (by simp)⟩

include H
theorem centers :
    PolyCost (fun i => centerCost (A i) (K i)) (3*d) ∧
    PolyCost (fun i => centerWidth (A i) (K i)) d := by
  have h := dimensions H
  have z := cn 0
  have one := cn 1
  have c := cn 64
  have a := (c.add (k.add one)).weaken (b := d) (by simp)
  have em := ((k.add a).add h.n).weaken (b := d) (by simp)
  have emb := sum h.n (k.add a) ((z.add (centered k)).add (scale k a))
  have prod := ((em.add em).add one).weaken (b := d) (by simp)
  have cov := (prod.add h.tau).weaken (b := d) (by simp)
  have tw := times em em
  have corr := sum h.tau prod ((z.add z).add tw)
  have mat := (z.add ((corr.add z).add (scale cov k))).add
    (plus k ((cov.add k).weaken (b := d) (by simp)))
  have offline := ((h.tau.mul (h.left.mul emb)).add (h.left.mul (h.left.mul mat))).add
    (factors k h.left)
  have cross := ((sum h.tau prod ((emb.add emb).add tw)).add z).add (scale cov k)
  have div := (c.add k).weaken (b := d) (by simp)
  have rt := (div.add div).weaken (b := d) (by simp)
  have rc := (z.add (root k)).add (scale div div)
  have f := ((rt.add em).add one).weaken (b := d) (by simp)
  have term := sum h.left f ((rc.add emb).add (times rt em))
  have upper := (cross.add term).add
    (plus ((cov.add k).weaken (b := d) (by simp)) ((f.add h.left).weaken (b := d) (by simp)))
  have lower := (emb.add z).add (scale em k)
  have tr := (offline.add upper).add lower
  have wt := ((((cov.add k).max (f.add h.left)).add one).max (em.add k)).weaken (b := d) (by simp)
  have inv := (k.add wt).add one
  have wd := (inv.add h.n).weaken (b := d) (by simp)
  exact ⟨((sum h.n inv ((z.add tr).add (times k wt))).add (quo wd)).weaken (by simp; omega),wd⟩

theorem perturb : PolyCost (fun i => perturbCost (A i) (K i)) (3*d) := by
  have h := dimensions H
  have z := cn 0
  have sm := ((cn 64).mul h.limbs).weaken (b := d) (by simp)
  have c := centers H k
  have x := sample k (z.weaken (Nat.zero_le d))
  have y := sample k c.2
  have seed := polyRows ((h.left.add h.tau).mul h.n) (x.1.add (z.add (cast x.2 k)))
  have count : PolyCost (fun i => Fintype.card (Coordinate (A i))) 0 := by
    simp only [Coordinate,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    exact (h.left.add h.tau).mul h.n
  have rnd := polyRows count (c.1.add (y.1.add (z.add (cast y.2 sm))))
  exact ((seed.add rnd).add (cn 1)).weaken (by simp)

end Bounds

end
end ExpLUTSaved.KeyNet
