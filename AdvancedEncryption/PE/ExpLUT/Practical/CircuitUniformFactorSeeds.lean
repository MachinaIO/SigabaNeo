import PE.ExpLUT.Practical.CircuitUniformFactorGPV

/-! Public seed and conditional Gaussian multiplier data on wires. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Variable
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open ExpLUTSaved.Uniform.KeyNet
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.EncNet (Frame)
variable {p : Params} {J : InputData p} {Wgt : S → BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}

variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : ∀ t, BlockSampler.Initialized J.profile (Wgt t))

open Param (Rotation Spectrum centerR)
variable {R : S → Rotation J} {A : S → Input p}
open ExpLUTSaved.KeyNet (seedDraw roundDraw)
include L z
def seedsNet (bank : Bank G Wgt) (d : Bits G (seedLen p) c) :
    Build G (seedCost p k) (SeedW J) (fun t => (seedDraw J.profile (z t)).read (c t)) := by
  unfold seedDraw
  apply drawFin (sz (q := 2*J.data.seedCut+1)) d
  intro i D e b l
  let B : CDT.Params := ⟨0,2^(48+64),FinitePE.factors⟩
  have g : CDT.shift B ≤ k := le_trans (by decide : CDT.shift (⟨0,2^(48+64),fun _ => 0⟩) ≤ 65) L.one
  apply mapBuild (g := fun _ => Int.cast (R := ZMod (2*J.data.seedCut+1))) (Variable.sampleNet B (bank.inc e) g (iconst (k := 0) 0 (by decide)) l (fun t => (z t).seed))
  intro E _ _ w
  exact castI (q := 2*J.data.seedCut+1) L.seed (iv w) E (Sub.refl _)

variable (bounds : ∀ t, Limits (R t).profile k)
include h bounds
def roundingR (bank : Bank G Wgt) {X : S → Fin (p.mB*p.n) → ZMod (2*J.data.seedCut+1)} (o : Spectrum k G R) (a : TrapW p G (fun t => (A t).T))
    (x : SeedW J G X) (d : Bits G (roundLen p) c) :
    Build G (roundCost p k) (Col p)
      (fun t => ((roundDraw (R t).profile ((R t).valid (z t)) (A t) (X t)).read (c t)).map pack) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  apply mapBuild (U := RowW (Coordinate p) Z) (v := 0) (u := roundCost p k)
  · unfold roundDraw
    apply drawRows sz _ d
    intro i D e b l
    obtain ⟨D1,r,center,y,he⟩ := centerR L h bounds (o.inc e) (sv _ (sv _ (sv _ sz)) e a) (sv _ sz e x) i
    apply before r
    have gen (sigma : ℕ) (eq : sigma = ⌊(J.profile.roundingStd : ℝ)*BlockSampler.IntegerTable.unit⌋₊) :
        Build D1 (sampleK (centerWidth p k) k) (I (outK (centerWidth p k) k))
          (fun t => FiniteSampler.sample ((BlockSampler.generated J.profile (Wgt t) (z t)).rounding
            (centers (A t) (R t).profile (X t) i)) (b t)) := by
      let B : CDT.Params := ⟨0,sigma,FinitePE.factors⟩
      have bd : CDT.shift B ≤ k := by dsimp only [B]; rw [eq]; exact L.rounding
      have valid (t : S) : BlockSampler.IntegerTable.Valid (CDT.actual (vary (withFactors B (Wgt t))
          (center t))) := by
        dsimp only [B]; rw [eq,he]; exact (z t).rounding _
      have g := Variable.sampleNet B (bank.inc (e.trans r.sub)) bd y (l.up r.sub) valid
      refine cast ?_ g
      dsimp only [B]
      subst sigma
      simp only [he]
      rfl
    apply mapBuild (gen J.data.roundSigma J.cert.rounding)
    intro E _ _ w
    exact castI h.qBits (iv w) E (Sub.refl _)
  intro D _ y b
  exact ⟨_,.nil,fun i j => b (.inl i,j),fun i j => b (.inr i,j)⟩

def perturbR (bank : Bank G Wgt) (o : Spectrum k G R) (a : TrapW p G (fun t => (A t).T))
    (d : Bits G (seedLen p+roundLen p) c) :
    Build G (perturbCost p k) (Col p)
      (fun t => (FiniteSampler.perturb (BlockSampler.generated J.profile (Wgt t) (z t))
        (scheme (A t) (R t).profile)).read (c t)) := by
  have eq (t : S) : (seedDraw J.profile (z t)).size = seedLen p := by
    simp only [seedDraw,FiniteSampler.Draw.rows,seedLen,Fintype.card_fin]
  change Build _ _ _ (fun t =>
    ((seedDraw J.profile (z t)).read ((c t).take (seedDraw J.profile (z t)).size)).bind (fun x =>
      ((roundDraw (R t).profile ((R t).valid (z t)) (A t) x).read ((c t).drop (seedDraw J.profile (z t)).size)).map pack))
  simp only [eq]
  apply Build.bind (seedsNet L z bank (takeBits d (Nat.le_add_right _ _))) scol
  intro D e X w
  exact roundingR h L z bounds (bank.inc e) (o.inc e) (sv _ (sv _ (sv _ sz)) e a) w
    ((dropBits d (n := seedLen p) rfl).up e)

end
end ExpLUTSaved.Uniform.Variable
