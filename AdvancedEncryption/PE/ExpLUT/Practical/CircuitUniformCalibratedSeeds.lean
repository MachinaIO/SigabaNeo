import PE.ExpLUT.Practical.CircuitUniformCalibratedGPV

/-! Public seed and conditional Gaussian multiplier data on wires. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Calibrated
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
variable {p : Params} {J : InputData p}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}

variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)

variable {R : S → Setting J} {A : S → Input p}
open ExpLUTSaved.KeyNet (seedDraw roundDraw)
include L
def seedsNet (bank : Variable.Bank G (fun t => (R t).bank)) (d : Bits G (seedLen p) c) :
    Build G (seedCost p k) (SeedW J) (fun t => (seedDraw (R t).profile (R t).z).read (c t)) := by
  unfold seedDraw
  apply drawFin (sz (q := 2*J.data.seedCut+1)) d
  intro i D e b l
  let B : CDT.Params := ⟨0,2^(48+64),FinitePE.factors⟩
  have g : CDT.shift B ≤ k := le_trans (by decide : CDT.shift (⟨0,2^(48+64),fun _ => 0⟩) ≤ 65) L.one
  apply mapBuild (g := fun _ => Int.cast (R := ZMod (2*J.data.seedCut+1))) (Variable.sampleNet B (bank.inc e) g (iconst (k := 0) 0 (by decide)) l (fun t => (R t).z.seed))
  intro E _ _ w
  exact castI (q := 2*J.data.seedCut+1) L.seed (iv w) E (Sub.refl _)

variable (bounds : ∀ t, Limits (R t).profile k)
include h bounds
def roundingR {X : S → Fin (p.mB*p.n) → ZMod (2*J.data.seedCut+1)} (o : Wires k G R) (a : TrapW p G (fun t => (A t).T))
    (x : SeedW J G X) (d : Bits G (roundLen p) c) :
    Build G (condCost p J.data.bits k) (Col p)
      (fun t => ((roundDraw (R t).profile (R t).z (A t) (X t)).read (c t)).map pack) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  apply mapBuild (U := RowW (Coordinate p) Z) (v := 0) (u := condCost p J.data.bits k)
  · unfold roundDraw
    apply drawRows sz _ d
    intro i D e b l
    obtain ⟨D1,r,center,y,he⟩ := centerR L h bounds (o.inc e) (sv _ (sv _ (sv _ sz)) e a) (sv _ sz e x) i
    apply before r
    have valid (t : S) : BlockSampler.IntegerTable.Valid (CDT.actual (vary (R t).round (center t))) := by
      rw [he,(R t).round_eq]
      exact (R t).z.rounding _
    have g := sampleAll (o.round.inc (e.trans r.sub)) o.le y (l.up r.sub) valid
    have gen : Build D1 (sampleCost J.data.bits (centerWidth p k) k) (I (outK (centerWidth p k) k))
          (fun t => FiniteSampler.sample ((BlockSampler.generated (R t).profile (R t).bank (R t).z).rounding
            (centers (A t) (R t).profile (X t) i)) (b t)) := by
      refine cast ?_ g
      apply congrArg (Build _ _ _)
      funext t
      simp only [he,Setting.round_eq]
      rfl
    apply mapBuild gen
    intro E _ _ w
    exact castI h.qBits (iv w) E (Sub.refl _)
  intro D _ y b
  exact ⟨_,.nil,fun i j => b (.inl i,j),fun i j => b (.inr i,j)⟩

def perturbR (o : Wires k G R) (a : TrapW p G (fun t => (A t).T))
    (d : Bits G (seedLen p+roundLen p) c) :
    Build G (perturbFee p J.data.bits k) (Col p)
      (fun t => (FiniteSampler.perturb (BlockSampler.generated (R t).profile (R t).bank (R t).z)
        (scheme (A t) (R t).profile)).read (c t)) := by
  have eq (t : S) : (seedDraw (R t).profile (R t).z).size = seedLen p := by
    simp only [seedDraw,FiniteSampler.Draw.rows,seedLen,Fintype.card_fin]
  change Build _ _ _ (fun t =>
    ((seedDraw (R t).profile (R t).z).read ((c t).take (seedDraw (R t).profile (R t).z).size)).bind (fun x =>
      ((roundDraw (R t).profile (R t).z (A t) x).read ((c t).drop (seedDraw (R t).profile (R t).z).size)).map pack))
  simp only [eq]
  apply Build.bind (seedsNet (R := R) L o.bank (takeBits d (Nat.le_add_right _ _))) scol
  intro D e X w
  exact roundingR h L bounds (o.inc e) (sv _ (sv _ (sv _ sz)) e a) w
    ((dropBits d (n := seedLen p) rfl).up e)

end
end ExpLUTSaved.Uniform.Calibrated
