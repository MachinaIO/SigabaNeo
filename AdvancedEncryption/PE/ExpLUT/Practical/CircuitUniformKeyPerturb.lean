import PE.ExpLUT.Practical.CircuitUniformKeyRows

/-! Seed draws and every conditional rounding draw of the actual spectral
perturbation. FiniteSampler.coordinateOrder determines the physical offsets. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.EncNet (Frame)
variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : BlockSampler.Initialized J.profile f) {A : S → Input p}

abbrev Col (p : Params) : Ctx S → (S → Column p) → Type :=
  Both (Vec p.mBar (Narrow p)) (Vec p.tau (Narrow p))
def scol : Stable (S := S) (Col p) := sb (sv _ (sv _ sz)) (sv _ (sv _ sz))

def seedLen (p : Params) := p.mB*p.n*FiniteSampler.width
def roundLen (p : Params) := Fintype.card (Coordinate p)*FiniteSampler.width
def seedUnit (k : ℕ) := sampleK 0 k+(0+toMod (outK 0 k) k)
def seedCost (p : Params) (k : ℕ) := rows (p.mB*p.n) (seedUnit k)
def roundUnit (p : Params) (k : ℕ) := centerCost p k+
  (sampleK (centerWidth p k) k+(0+toMod (outK (centerWidth p k) k) (SetupNet.small p)))
def roundCost (p : Params) (k : ℕ) := rows (Fintype.card (Coordinate p)) (roundUnit p k)
def perturbCost (p : Params) (k : ℕ) := seedCost p k+roundCost p k+1

open ExpLUTSaved.KeyNet (seedDraw roundDraw)

include L z
def seedsNet (d : Bits G (seedLen p) c) :
    Build G (seedCost p k) (SeedW J) (fun t => (seedDraw J.profile z).read (c t)) := by
  unfold seedDraw
  apply drawFin (sz (q := 2*J.data.seedCut+1)) d
  intro i D _ b l
  let B : CDT.Params := ⟨0,2^(48+64),f⟩
  have g : CDT.shift B ≤ k := le_trans (by decide : CDT.shift (⟨0,2^(48+64),fun _ => 0⟩) ≤ 65) L.one
  apply mapBuild (g := fun _ => Int.cast (R := ZMod (2*J.data.seedCut+1))) (sampleNet B g (iconst (k := 0) 0 (by decide)) l (fun _ => z.seed))
  intro E _ _ w
  exact castI (q := 2*J.data.seedCut+1) L.seed (iv w) E (Sub.refl _)

include h
def roundingNet {X : S → Fin (p.mB*p.n) → ZMod (2*J.data.seedCut+1)} (a : TrapW p G (fun t => (A t).T))
    (x : SeedW J G X) (d : Bits G (roundLen p) c) :
    Build G (roundCost p k) (Col p)
      (fun t => ((roundDraw J.profile z (A t) (X t)).read (c t)).map pack) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  apply mapBuild (U := RowW (Coordinate p) Z) (v := 0) (u := roundCost p k)
  · unfold roundDraw
    apply drawRows sz _ d
    intro i D e b l
    obtain ⟨D1,r,center,y,he⟩ := centerNet L h (sv _ (sv _ (sv _ sz)) e a) (sv _ sz e x) i
    apply before r
    have gen (sigma : ℕ) (eq : sigma = ⌊(J.profile.roundingStd : ℝ)*BlockSampler.IntegerTable.unit⌋₊) :
        Build D1 (sampleK (centerWidth p k) k) (I (outK (centerWidth p k) k))
          (fun t => FiniteSampler.sample ((BlockSampler.generated J.profile f z).rounding
            (centers (A t) J.profile (X t) i)) (b t)) := by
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

def perturbNet (a : TrapW p G (fun t => (A t).T))
    (d : Bits G (seedLen p+roundLen p) c) :
    Build G (perturbCost p k) (Col p)
      (fun t => (FiniteSampler.perturb (BlockSampler.generated J.profile f z)
        (scheme (A t) J.profile)).read (c t)) := by
  have eq : (seedDraw J.profile z).size = seedLen p := by
    simp only [seedDraw,FiniteSampler.Draw.rows,seedLen,Fintype.card_fin]
  change Build _ _ _ (fun t =>
    ((seedDraw J.profile z).read ((c t).take (seedDraw J.profile z).size)).bind (fun x =>
      ((roundDraw J.profile z (A t) x).read ((c t).drop (seedDraw J.profile z).size)).map pack))
  rw [eq]
  apply Build.bind (seedsNet L z (takeBits d (Nat.le_add_right _ _))) scol
  intro D e X w
  exact roundingNet h L z (sv _ (sv _ (sv _ sz)) e a) w
    ((dropBits d (n := seedLen p) rfl).up e)

end
end ExpLUTSaved.Uniform.KeyNet
