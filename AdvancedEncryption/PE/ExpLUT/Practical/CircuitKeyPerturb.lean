import PE.ExpLUT.Practical.CircuitKeyRows

/-! Seed draws and every conditional rounding draw of the actual spectral
perturbation. FiniteSampler.coordinateOrder determines the physical offsets. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open CDT.Moving
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits P k) (W : WideEnough p k)
  (z : BlockSampler.Initialized P f) {A : S → Input p}

abbrev Col (p : Params) : Ctx S → (S → Column p) → Prop :=
  Both (Vec p.mBar (Narrow p)) (Vec p.tau (Narrow p))
theorem scol : Stable (S := S) (Col p) := sb (sv _ (sv _ sz)) (sv _ (sv _ sz))

def seedLen (p : Params) := p.mB*p.n*FiniteSampler.width
def roundLen (p : Params) := Fintype.card (Coordinate p)*FiniteSampler.width
def seedUnit (k : ℕ) := sampleK 0 k+(0+toMod (outK 0 k) k)
def seedCost (p : Params) (k : ℕ) := rows (p.mB*p.n) (seedUnit k)
def roundUnit (p : Params) (k : ℕ) := centerCost p k+
  (sampleK (centerWidth p k) k+(0+toMod (outK (centerWidth p k) k) (SetupNet.small p)))
def roundCost (p : Params) (k : ℕ) := rows (Fintype.card (Coordinate p)) (roundUnit p k)
def perturbCost (p : Params) (k : ℕ) := seedCost p k+roundCost p k+1

def seedDraw (P : Profile p) (z : BlockSampler.Initialized P f) :=
  FiniteSampler.Draw.rows (finCongr (Fintype.card_fin (p.mB*p.n)).symm) FiniteSampler.width
    fun _ : Fin (p.mB*p.n) => Option.map (Int.cast (R := ZMod (2*P.seedCut+1))) ∘
      FiniteSampler.sample (BlockSampler.generated P f z).seed

def roundDraw (P : Profile p) (z : BlockSampler.Initialized P f) (A : Input p) (x : Seeds P) :=
  FiniteSampler.Draw.rows (FiniteSampler.coordinateOrder p) FiniteSampler.width fun i : Coordinate p =>
    Option.map (Int.cast (R := ZMod p.q)) ∘
      FiniteSampler.sample ((BlockSampler.generated P f z).rounding (centers A P x i))

include L z
theorem seedsNet (d : Bits G (seedLen p) c) :
    Build G (seedCost p k) (SeedW P) (fun t => (seedDraw P z).read (c t)) := by
  unfold seedDraw
  apply drawFin sz d
  intro i D _ b l
  let B : CDT.Params := ⟨0,2^(48+64),f⟩
  have g : CDT.shift B ≤ k := le_trans (by decide : CDT.shift (⟨0,2^(48+64),fun _ => 0⟩) ≤ 65) L.one
  apply mapBuild (sampleNet B g (iconst (k := 0) 0 (by decide)) l (fun _ => z.seed))
  intro E _ _ w
  exact castI L.seed (iv w) E (Set.Subset.refl _)

include h
theorem roundingNet {X : S → Seeds P} (a : TrapW p G (fun t => (A t).T))
    (x : SeedW P G X) (d : Bits G (roundLen p) c) :
    Build G (roundCost p k) (Col p)
      (fun t => ((roundDraw P z (A t) (X t)).read (c t)).map pack) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  apply mapBuild (U := RowW (Coordinate p) Z) (v := 0) (u := roundCost p k)
  · unfold roundDraw
    apply drawRows sz _ d
    intro i D e b l
    obtain ⟨_,r,y⟩ := centerNet L h a x i D e
    let B : CDT.Params := ⟨0,⌊(P.roundingStd : ℝ)*BlockSampler.IntegerTable.unit⌋₊,f⟩
    apply before r
    apply mapBuild (sampleNet B L.rounding y (l.up r.sub) (fun t => z.rounding _))
    intro E _ _ w
    exact castI h.qBits (iv w) E (Set.Subset.refl _)
  intro D _ y b
  exact ⟨_,.nil,fun i j => b (.inl i,j),fun i j => b (.inr i,j)⟩

theorem perturbNet (a : TrapW p G (fun t => (A t).T))
    (d : Bits G (seedLen p+roundLen p) c) :
    Build G (perturbCost p k) (Col p)
      (fun t => (FiniteSampler.perturb (BlockSampler.generated P f z)
        (scheme (A t) P)).read (c t)) := by
  have eq : (seedDraw P z).size = seedLen p := by
    simp only [seedDraw,FiniteSampler.Draw.rows,seedLen,Fintype.card_fin]
  change Build _ _ _ (fun t =>
    ((seedDraw P z).read ((c t).take (seedDraw P z).size)).bind (fun x =>
      ((roundDraw P z (A t) x).read ((c t).drop (seedDraw P z).size)).map pack))
  rw [eq]
  apply Build.bind (seedsNet L z (takeBits d (Nat.le_add_right _ _))) scol
  intro D e X w
  exact roundingNet h L z (sv _ (sv _ (sv _ sz)) e a) w
    ((dropBits d (n := seedLen p) rfl).up e)

end
end ExpLUTSaved.KeyNet
