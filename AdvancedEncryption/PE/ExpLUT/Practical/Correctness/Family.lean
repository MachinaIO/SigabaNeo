import PE.ExpLUT.Practical.Correctness.Assembly

/-! Nonuniform four-stage resource bounds under Fits, explicit public width,
depth and retry growth. Each witness proves full replay and distributional
correctness with its own gate lists. A uniform generator requires a further
construction mapping descriptions to these lists. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

open BlockSampler CoinLoader CoinLoader.Gates ExpLUTSaved SigabaNeo

variable {A : ℕ → Params} {d : ℕ}

def Gates.count {C : Core p} (G : Gates C) :=
  G.setup.gates.length + G.key.gates.length + G.enc.gates.length + G.dec.gates.length

def Gates.storage {C : Core p} (G : Gates C) :=
  G.setup.cells + G.key.cells + G.enc.cells + G.dec.cells

/-- All size bounds concern the same four machines that implement the joint
law. Cost is the sum of the four clocks and canonical description lengths. -/
def Family (H : ∀ i, Fits (A i)) (C : ∀ i, Core (A i)) (d : ℕ) : Prop :=
  ∃ G : ∀ i, Gates (C i), (∀ i, Executes (H i) (G i).machines) ∧
    PolyCost (fun i => (G i).count) (6*max 1 d) ∧
    PolyCost (fun i => (G i).storage) (6*max 1 d) ∧
    PolyCost (fun i => cost (G i).machines) (24*max 1 d)

private theorem four {x y z w : ℕ → ℕ} {a b c e m : ℕ}
    (hx : PolyCost x a) (hy : PolyCost y b) (hz : PolyCost z c) (hw : PolyCost w e)
    (le : max (max (max a b) c) e ≤ m) :
    PolyCost (fun i => x i + y i + z i + w i) m :=
  (((hx.add hy).add hz).add hw).weaken le

variable (H : ∀ i, Fits (A i))
  (safe : ∀ i, Safe (A i))
  (trap : ∀ i, (A i).sigmaT = trapdoorStdDev)
  (err : ∀ i, (A i).sigmaChi = 0 ∨ (A i).sigmaChi = 319/100)
  (depth : PolyCost (fun i => (A i).tMax) d)

include H trap in
theorem setup_scale : SetupNet.Linear A (fun _ => factors) := by
  have D := dimensions H
  refine ⟨D.n.weaken (by decide), D.limbs.weaken (by decide), D.left.weaken (by decide),
    D.tau.weaken (by decide), D.ell.weaken (by decide), D.helpers.weaken (by decide),
    D.companions.weaken (by decide), ((PolyCost.const 0).weaken (by decide)).mono ?_⟩
  intro i
  simp only [Noise.params, trap i]
  norm_num [ExpLUTSaved.CDT.shift, ExpLUTSaved.CDT.U, trapdoorStdDev]

include H err in
theorem enc_scale (j : ℕ) : EncNet.Scales A (fun _ => factors) j := by
  apply EncNet.scales_of_fits H
  refine ((PolyCost.const 0).weaken (Nat.zero_le j)).mono ?_
  intro i
  have hi : ⌊(A i).sigmaChi * ExpLUTSaved.CDT.U⌋₊ / ExpLUTSaved.CDT.U < 8 := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    rcases err i with e|e <;> rw [e] <;>
      apply (Nat.floor_lt (by norm_num [ExpLUTSaved.CDT.U])).mpr <;>
      norm_num [ExpLUTSaved.CDT.U]
  simp only [Noise.params, EncNet.config, ExpLUTSaved.CDT.shift, hi, ↓reduceIte, le_refl]

include safe trap err depth in
theorem assemble_family (body : ∀ i, KeyBody (A i) factors) {U : ℕ → ℕ} {e : ℕ}
    (bound : e ≤ 4*d)
    (key : KeyNet.Bounds.Family H (fun i => (body i).bits) U (fun i => (body i).run) e) :
    Family H (fun i => protocol (H i) (body i)) d := by
  obtain ⟨k,_,kg,kc,_,_,_,km⟩ := key
  obtain ⟨a,ag,ac,am⟩ := SetupNet.family (setup_scale H trap) H
  obtain ⟨v,_,vg,vc,_,_,_,vm⟩ := EncNet.family (enc_scale H err d) H
  obtain ⟨r,_,rg,rc,_,_,_,rm⟩ := DecNet.family H depth
  let G : ∀ i, Gates (protocol (H i) (body i)) := fun i => ⟨a i,k i,v i,r i⟩
  exact ⟨G, fun i => executes (H i) (body i) (safe i) (G i).machines,
    four ag kg vg rg (by omega), four ac kc vc rc (by omega), four am km vm rm (by omega)⟩

variable {P : ∀ i, SpectralSampler.Profile (A i)}
  (z : ∀ i, Initialized (P i) factors)
  (root : ∀ i, KeyNet.Roots (P i))
  (width : PolyCost (fun i => KeyNet.profileBits (P i)) d)
include safe trap err depth root width

theorem original_family :
    Family H (fun i => FinitePE.core (H i) (P i) factors (generated (P i) factors (z i))) d :=
  assemble_family H safe trap err depth
    (fun i => original (H i) (P i) factors (generated (P i) factors (z i)))
    (e := 3*d) (by omega)
    (KeyNet.Bounds.publicClassical H width depth z root (fun _ => factors))

variable {B : ℕ → Extension.Profile} {R : ℕ → ℕ}
  (step : PolyCost (fun i => (B i).step.size) d)
  (cut : PolyCost (fun i => (B i).cutoff.size) d)
  (retry : PolyCost R d)
include step cut retry

theorem indexed_family :
    Family H (fun i => Extension.indexedCore (H i) (P i)
      (generated (P i) factors (z i)) (B i) (R i)) d :=
  assemble_family H safe trap err depth
    (fun i => indexed (H i) (P i) (generated (P i) factors (z i)) (B i) (R i))
    (e := 3*d) (by omega)
    (KeyNet.Bounds.publicIndexed H width depth z root step cut retry)

theorem column_family :
    Family H (fun i => ColumnRetry.core (H i) (P i)
      (generated (P i) factors (z i)) (R i) (B i)) d :=
  assemble_family H safe trap err depth
    (fun i => retried (H i) (P i) (generated (P i) factors (z i)) (B i) (R i))
    (e := 4*d) le_rfl
    (KeyNet.Bounds.publicRetry H width depth z root step cut retry)

#print axioms assemble_family
#print axioms original_family
#print axioms indexed_family
#print axioms column_family
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
