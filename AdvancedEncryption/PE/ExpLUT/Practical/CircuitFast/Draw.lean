import PE.ExpLUT.Practical.CircuitFast.Inverse

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v d : ℕ} {α β : Type}
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {X : S → Seeds P} {A : S → Input p} {c : S → List Bool}
open CDT.Moving DecNet
variable (h : FinitePE.Fits p) (L : Limits P k) (W : WideEnough p k)
  (z : BlockSampler.Initialized P f) (d : ℕ)
def roundUnit (p : Params) (k d : ℕ) := centerCost p k d+
  (sampleK (centerWidth p k d) k+(0+toMod (outK (centerWidth p k d) k) (SetupNet.small p)))
def roundCost (p : Params) (k d : ℕ) := rows (Fintype.card (Coordinate p)) (roundUnit p k d)
def perturbCost (p : Params) (k d : ℕ) := seedCost p k+roundCost p k d+1

def roundDraw (d : ℕ) (P : Profile p) (z : BlockSampler.Initialized P f) (A : Input p) (x : Seeds P) :=
  FiniteSampler.Draw.rows (FiniteSampler.coordinateOrder p) FiniteSampler.width fun i : Coordinate p =>
    Option.map (Int.cast (R := ZMod p.q)) ∘
      FiniteSampler.sample ((BlockSampler.generated P f z).rounding (FastTransform.rawCenters d A P x i))

include h L z
theorem roundingNet {X : S → Seeds P} (a : TrapW p G (fun t => (A t).T))
    (x : SeedW P G X) (tape : Bits G (roundLen p) c) :
    Build G (roundCost p k d) (Col p)
      (fun t => ((roundDraw d P z (A t) (X t)).read (c t)).map pack) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  apply mapBuild (U := RowW (Coordinate p) Z) (v := 0) (u := roundCost p k d)
  · unfold roundDraw
    apply drawRows sz _ tape
    intro i D e b l
    obtain ⟨_,r,y⟩ := centerNet L.toStatic d h a x i D e
    let B : CDT.Params := ⟨0,⌊(P.roundingStd : ℝ)*BlockSampler.IntegerTable.unit⌋₊,f⟩
    apply before r
    apply mapBuild (sampleNet B L.rounding y (l.up r.sub) (fun t => z.rounding _))
    intro E _ _ w
    exact castI h.qBits (iv w) E (Set.Subset.refl _)
  intro D _ y b
  exact ⟨_,.nil,fun i j => b (.inl i,j),fun i j => b (.inr i,j)⟩

theorem perturbNet (a : TrapW p G (fun t => (A t).T))
    (tape : Bits G (seedLen p+roundLen p) c) :
    Build G (perturbCost p k d) (Col p)
      (fun t => (FiniteSampler.perturb (BlockSampler.generated P f z)
        (FastTransform.rawScheme d (A t) P)).read (c t)) := by
  have eq : (seedDraw P z).size = seedLen p := by
    simp only [seedDraw,FiniteSampler.Draw.rows,seedLen,Fintype.card_fin]
  change Build _ _ _ (fun t =>
    ((seedDraw P z).read ((c t).take (seedDraw P z).size)).bind (fun x =>
      ((roundDraw d P z (A t) x).read ((c t).drop (seedDraw P z).size)).map pack))
  rw [eq]
  apply Build.bind (seedsNet L z (takeBits tape (Nat.le_add_right _ _))) scol
  intro D e X w
  exact roundingNet h L z d (sv _ (sv _ (sv _ sz)) e a) w
    ((dropBits tape (n := seedLen p) rfl).up e)


end
end ExpLUTSaved.KeyNet.Fast
