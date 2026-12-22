import PE.ExpLUT.Practical.CircuitFast.Offline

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
open FastTransform (applyQ slots seedQ lowerQ)
variable (L : Static P k) (d : ℕ) (h : FinitePE.Fits p)
def crossCost (p : Params) (k d : ℕ) :=
  sumC p.tau (prodWidth p k d) (fwCost p k d+fwCost p k d+timesC (fwBits p k d) (fwBits p k d))
    +0+scaleC (covWidth p k d) k
def factorWidth (p : Params) (k d : ℕ) := rootWidth (capacity p k d)+fwBits p k d+1
def termCost (p : Params) (k d : ℕ) := sumC p.mBar (factorWidth p k d)
  (rootCost (capacity p k d)+fwCost p k d+timesC (rootWidth (capacity p k d)) (fwBits p k d))
def upperCost (p : Params) (k d : ℕ) := crossCost p k d+termCost p k d+
  addC (covWidth p k d+k) (factorWidth p k d+p.mBar)
def upperWidth (p : Params) (k d : ℕ) :=
  max (covWidth p k d+k) (factorWidth p k d+p.mBar)+1
def lowerCost (p : Params) (k d : ℕ) := fwCost p k d+0+scaleC (fwBits p k d) k
def transCost (p : Params) (k d : ℕ) := offlineCost p k d + upperCost p k d + lowerCost p k d
def transWidth (p : Params) (k d : ℕ) := max (upperWidth p k d) (fwBits p k d+k)

include L h
theorem upperNet (w : TrapW p G (fun t => (A t).T)) (x : SeedW P G X)
    (j : Fin p.n) (a : Fin p.mBar) :
    CP G (offlineCost p k d+upperCost p k d) (upperWidth p k d)
      (fun t => applyQ d (A t) P (seedQ d P (X t)) (.inl a) j) := by
  intro D e
  obtain ⟨E,r,f⟩ := offlineNet L d h (A := A) (sv _ (sv _ (sv _ sz)) e w) j
  have z := sv _ sz (e.trans r.sub) x
  have v := sv _ (sv _ (sv _ sz)) (e.trans r.sub) w
  have cr : RealW k E (fun _ => cross P) := rStatic
    (by unfold cross; rw [L.precision]; exact gridQ _) (L.coeff _ (by simp))
  have part : CP E (upperCost p k d) (upperWidth p k d)
      (fun t => applyQ d (A t) P (seedQ d P (X t)) (.inl a) j) := by
    simp only [applyQ,lowerQ]
    apply cAdd
    · apply cScale _ (rv cr)
      apply cSum
      intro i
      exact cTimes (blockNet L d h v j i a) (whiteNet L d z (.inr i) j)
    apply cSum
    intro i
    exact cTimes (scaledNet f i a) (whiteNet L d z (.inl i) j)
  obtain ⟨_,s,y⟩ := part E (Set.Subset.refl _)
  exact ⟨_,r.seq s,y⟩

theorem transNet (w : TrapW p G (fun t => (A t).T)) (x : SeedW P G X)
    (i : SpectralSampler.Row p) (j : Fin p.n) :
    CP G (transCost p k d) (transWidth p k d)
      (fun t => applyQ d (A t) P (seedQ d P (X t)) i j) := by
  intro D e
  cases i with
  | inl a =>
    obtain ⟨_,r,y⟩ := upperNet L d h w x j a D e
    exact ⟨_,r.weaken (Nat.le_add_right _ _),y.expand (le_max_left _ _)⟩
  | inr l =>
    have br : RealW k G (fun _ => bottomRoot P) := rStatic
      (by unfold bottomRoot; rw [L.precision]; exact gridRoot _) (L.coeff _ (by simp))
    obtain ⟨_,r,y⟩ := cScale (whiteNet L d x (.inr l) j) (rv br) D e
    simp only [applyQ]
    exact ⟨_,r.weaken (Nat.le_add_left _ _),y.expand (le_max_right _ _)⟩


end
end ExpLUTSaved.KeyNet.Fast
