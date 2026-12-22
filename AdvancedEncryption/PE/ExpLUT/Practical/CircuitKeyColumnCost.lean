import PE.ExpLUT.Practical.CircuitKeySamplerCost

/-! The GPV transcript has linear width in the number of allocated digits.
Polynomial bounds below use the algorithm and platform bounds in Fits. -/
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
include H
theorem digits : PolyCost (fun i => (A i).digitsPerLimb) 0 := by
  apply (cn 62).mono
  intro i
  have a := (H i).limb
  have b := (H i).alg.2.2.2.1
  exact (Nat.div_le_self _ _).trans (by omega)

include k in
theorem gpv :
    PolyCost (fun i => stepsCost (A i) (K i)) (3*d) ∧
    PolyCost (fun i => digitsCost (A i) (K i) (transcriptWidth (A i) (K i))) (2*d) := by
  have h := dimensions H
  have z := cn 0
  have one := cn 1
  have sm := (cn 64).mul h.limbs
  have l := digits H
  have count := h.n.mul h.tau
  have m := (count.mul ((((cn 2).mul k).add l).add (cn 135))).weaken (b := d) (by simp)
  have r := sm.mul (polyStep k)
  have a := (z.add z).add (mul k m)
  have b := k.max (k.add m)
  have lift := (r.add a).add (add b)
  have maxw := (b.add one).max ((k.add m).add l)
  have rem := (lift.add (l.mul (a.add (add ((k.add m).add l))))).add (add maxw)
  have rw := (maxw.add one).weaken (b := d) (by simp)
  have dw := ((m.max rw).add one).weaken (b := d) (by simp)
  have step := (((cn 64).add (rw.add k)).max k).weaken (b := d) (by simp)
  have f := (((cn 64).add k).max k).weaken (b := d) (by simp)
  have c := ((r.add z).add (quo f)).add ((((rem.add z).add (mul rw k)).add z).add (quo step))
  have t := (z.add rem).add (add (m.max rw))
  exact ⟨(count.mul ((c.add (sample k step).1).add one)).weaken (by simp; omega),
    (h.tau.mul (h.n.mul (t.add (cast dw (sm.weaken (by simp)))))).weaken (by simp; omega)⟩

theorem ring :
    PolyCost (fun i => syndromeCost (A i)) 0 ∧
    PolyCost (fun i => stackCost (A i)) 0 ∧
    PolyCost (fun i => targetCost (A i)) 0 ∧
    PolyCost (fun i => assembleCost (A i)) 0 := by
  have h := dimensions H
  have z := cn 0
  have one := cn 1
  have n := h.n
  have w := (cn 64).mul h.limbs
  have v := (cn 128).mul h.limbs
  have a := polyAdd w
  have b := polyMul w
  have plus := n.mul a
  have sub := n.mul (b.add a)
  have mul := n.mul (n.mul ((b.add b).add a))
  have aut := n.mul (n.mul ((b.add a).add a))
  have m := ((z.add z).add mul).add a
  have row := n.mul (h.left.mul m)
  have r := (z.add row).add sub
  have s := ((row.add (n.mul (h.tau.mul (((r.add z).add mul).add a)))).add plus)
  have st := (h.left.mul ((z.add (n.mul (h.tau.mul m))).add plus)).add
    (h.tau.mul ((z.add z).add plus))
  have u := v.add one
  have div := u.mul (((u.mul (polyStep u)).add (u.mul (cn 4))).add one)
  have down := n.mul (((u.mul (cn 5)).add div).add (u.mul (polyStep w)))
  have dc := (z.add (n.mul (polyMul v))).add down
  have entry := (((z.add aut).add z).add sub).add (dc.add aut)
  have body := n.mul (h.key.mul (((entry.add z).add mul).add a))
  exact ⟨(z.add s).add sub,st,(h.left.mul (z.add down)).add (((z.add body).add sub).add aut),
    h.key.mul (z.add aut)⟩

theorem checks {N : ℕ → ℕ} (n : PolyCost N 0) :
    PolyCost (fun i => checkCost (A i) (N i)) 0 := by
  have h := dimensions H
  have w := (cn 64).mul h.limbs
  have a := w.add (cn 2)
  have c := (((centered w).add (a.mul (cn 5))).add (a.mul (cn 4))).add (cn 1)
  exact (n.mul ((h.n.mul c).add h.n)).add n

theorem checked : PolyCost (fun i => checkedCost (A i)) 0 :=
  (ring H).2.2.2.add (checks H (dimensions H).key)

include k in
theorem column : PolyCost (fun i => columnCost (A i) (K i)) (3*d) := by
  have a := ring H
  have b := gpv H k
  exact (((perturb H k).add (a.1.add (b.1.add (b.2.add a.2.1)))).add (cn 1)).weaken
    (by simp)

end Bounds

end
end ExpLUTSaved.KeyNet
