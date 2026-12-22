import PE.ExpLUT.Practical.CircuitUniformSpectra
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Param
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

open FinitePE ExpLUTSaved.Uniform.Moving ExpLUTSaved.Uniform.DecNet
variable {f : BlockSampler.Factors} {R : S → Rotation J} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : BlockSampler.Initialized J.profile f) {A : S → Input p}
  (bounds : ∀ t, Limits (R t).profile k)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}
include h L z bounds

open ExpLUTSaved.KeyNet (seedDraw roundDraw)
omit h L z bounds in
theorem Rotation.valid (a : Rotation J) (z : BlockSampler.Initialized J.profile f) :
    BlockSampler.Initialized a.profile f :=
  ⟨z.grid,z.precision,z.seed_range,z.seed,z.rounding,z.gadget⟩

def roundingR {X : S → Fin (p.mB*p.n) → ZMod (2*J.data.seedCut+1)} (o : Spectrum k G R) (a : TrapW p G (fun t => (A t).T))
    (x : SeedW J G X) (d : Bits G (roundLen p) c) :
    Build G (roundCost p k) (Col p)
      (fun t => ((roundDraw (R t).profile ((R t).valid z) (A t) (X t)).read (c t)).map pack) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  apply mapBuild (U := RowW (Coordinate p) Z) (v := 0) (u := roundCost p k)
  · unfold roundDraw
    apply drawRows sz _ d
    intro i D e b l
    obtain ⟨D1,r,center,y,he⟩ := centerR L h bounds (o.inc e) (sv _ (sv _ (sv _ sz)) e a) (sv _ sz e x) i
    apply before r
    have gen (sigma : ℕ) (eq : sigma = ⌊(J.profile.roundingStd : ℝ)*BlockSampler.IntegerTable.unit⌋₊) :
        Build D1 (sampleK (centerWidth p k) k) (I (outK (centerWidth p k) k))
          (fun t => FiniteSampler.sample ((BlockSampler.generated J.profile f z).rounding
            (centers (A t) (R t).profile (X t) i)) (b t)) := by
      let B : CDT.Params := ⟨0,sigma,f⟩
      have bd : CDT.shift B ≤ k := by dsimp only [B]; rw [eq]; exact L.rounding
      have valid (t : S) : BlockSampler.IntegerTable.Valid (CDT.actual (vary B
          (center t))) := by
        dsimp only [B]; rw [eq,he]; exact z.rounding _
      have g := sampleNet B bd y (l.up r.sub) valid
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

def perturbR (o : Spectrum k G R) (a : TrapW p G (fun t => (A t).T))
    (d : Bits G (seedLen p+roundLen p) c) :
    Build G (perturbCost p k) (Col p)
      (fun t => (FiniteSampler.perturb (BlockSampler.generated J.profile f z)
        (scheme (A t) (R t).profile)).read (c t)) := by
  have eq : (seedDraw J.profile z).size = seedLen p := by
    simp only [seedDraw,FiniteSampler.Draw.rows,seedLen,Fintype.card_fin]
  change Build _ _ _ (fun t =>
    ((seedDraw J.profile z).read ((c t).take (seedDraw J.profile z).size)).bind (fun x =>
      ((roundDraw (R t).profile ((R t).valid z) (A t) x).read ((c t).drop (seedDraw J.profile z).size)).map pack))
  rw [eq]
  apply Build.bind (seedsNet L z (takeBits d (Nat.le_add_right _ _))) scol
  intro D e X w
  exact roundingR h L z bounds (o.inc e) (sv _ (sv _ (sv _ sz)) e a) w
    ((dropBits d (n := seedLen p) rfl).up e)

end ExpLUTSaved.Uniform.Param
