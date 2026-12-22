import PE.ExpLUT.Practical.CircuitUniformKeySpectral

/-! Transform white seeds in both blocks, then inverse embed and truncate
to the exact signed Q64 center used by the conditional CDT. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FixedPoint
open scoped ComplexConjugate
variable {a b : S → ℝ} {x y : S → ℂ}
open SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough assembled)
variable {p : Params} {J : InputData p}
variable {A : S → Input p} {X : S → Fin (p.mB*p.n) → ZMod (2*J.data.seedCut+1)} (L : Limits J.profile k) (h : FinitePE.Fits p)

def crossCost (p : Params) (k : ℕ) :=
  sumC p.tau (prodWidth p k) (embCost p k+embCost p k+timesC (embWidth p k) (embWidth p k))
    +0+scaleC (covWidth p k) k
def rootWidth (k : ℕ) := divWidth k+(64+k)
def factorWidth (p : Params) (k : ℕ) := rootWidth k+embWidth p k+1
def termCost (p : Params) (k : ℕ) := sumC p.mBar (factorWidth p k)
  (rootCost k+embCost p k+timesC (rootWidth k) (embWidth p k))
def upperCost (p : Params) (k : ℕ) := crossCost p k+termCost p k+
  addC (covWidth p k+k) (factorWidth p k+p.mBar)
def upperWidth (p : Params) (k : ℕ) :=
  max (covWidth p k+k) (factorWidth p k+p.mBar)+1
def lowerCost (p : Params) (k : ℕ) := embCost p k+0+scaleC (embWidth p k) k
def transCost (p : Params) (k : ℕ) := offlineCost p k + upperCost p k + lowerCost p k
def transWidth (p : Params) (k : ℕ) := max (upperWidth p k) (embWidth p k+k)

include L h
def upperNet (w : TrapW p G (fun t => (A t).T)) (x : SeedW J G X)
    (j : Fin p.n) (a : Fin p.mBar) :
    CP G (offlineCost p k+upperCost p k) (upperWidth p k)
      (fun t => transformed (A t) J.profile (X t) (.inl a) j) := by
  intro D e
  obtain ⟨E,r,f⟩ := offlineNet L h (A := A) (sv _ (sv _ (sv _ sz)) e w) j
  have z := sv _ sz (e.trans r.sub) x
  have v := sv _ (sv _ (sv _ sz)) (e.trans r.sub) w
  have cr : RealW k E (fun _ => cross J.profile) := rStatic
    J.cert.cross (L.coeff _ (by simp))
  have part : CP E (upperCost p k) (upperWidth p k)
      (fun t => transformed (A t) J.profile (X t) (.inl a) j) := by
    simp only [transformed,L.precision]
    apply cAdd
    · apply cScale _ (rv cr)
      apply cSum
      intro i
      exact cTimes (blockNet L.toStatic h v j i a) (whiteNet L.toStatic z (.inr i) j)
    apply cSum
    intro i
    exact cTimes (scaledNet f i a) (whiteNet L.toStatic z (.inl i) j)
  obtain ⟨_,s,y⟩ := part E (Sub.refl _)
  exact ⟨_,r.seq s,y⟩

def transNet (w : TrapW p G (fun t => (A t).T)) (x : SeedW J G X)
    (i : SpectralSampler.Row p) (j : Fin p.n) :
    CP G (transCost p k) (transWidth p k)
      (fun t => transformed (A t) J.profile (X t) i j) := by
  intro D e
  cases i with
  | inl a =>
    obtain ⟨_,r,y⟩ := upperNet L h w x j a D e
    exact ⟨_,r.weaken (Nat.le_add_right _ _),y.expand (le_max_left _ _)⟩
  | inr l =>
    have br : RealW k G (fun _ => bottomRoot J.profile) := rStatic
      J.cert.bottom (L.coeff _ (by simp))
    obtain ⟨_,r,y⟩ := cScale (whiteNet L.toStatic x (.inr l) j) (rv br) D e
    simp only [transformed,L.precision]
    exact ⟨_,r.weaken (Nat.le_add_left _ _),y.expand (le_max_right _ _)⟩

def invWidth (p : Params) (k : ℕ) := k+transWidth p k+1
def centerWidth (p : Params) (k : ℕ) := invWidth p k+p.n
def invCost (p : Params) (k : ℕ) :=
  sumC p.n (invWidth p k) (0+transCost p k+timesC k (transWidth p k))
def centerCost (p : Params) (k : ℕ) := invCost p k+quoI (centerWidth p k)

def centerNet (w : TrapW p G (fun t => (A t).T)) (x : SeedW J G X)
    (i : Coordinate p) :
    Σ H, Plan G H (centerCost p k) ×' Σ x, I (centerWidth p k) H x ×'
      ∀ t, x t = centers (A t) J.profile (X t) i := by
  have f : CP G (invCost p k) (centerWidth p k) (fun t => ∑ j, LDL.times 64 (conj (J.profile.roots j i.2))
    (transformed (A t) J.profile (X t) i.1 j)) :=
    cSum (fun j => cTimes (adjC (cv (rotNet J L.toStatic j i.2))) (transNet L h w x i.1 j))
  obtain ⟨D,b1,y⟩ := f G (Sub.refl _)
  obtain ⟨a,v,g⟩ := y.1
  have hn : (p.n : ℤ).natAbs < 2^centerWidth p k := by
    rw [Int.natAbs_natCast]
    exact p.n.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  obtain ⟨_,r,z⟩ := divideI v (iconst p.n hn)
  refine ⟨_,b1.seq r,_,z,fun t => ?_⟩
  symm
  simp only [centers,L.precision]
  change trunc ((_ : ℂ).re / p.n * 2^64) = _
  dsimp only at g
  rw [←g,←trunc_div (a t) p.n (by exact_mod_cast h.hn.ne')]
  unfold decode
  push_cast
  congr 1
  field_simp

end
end ExpLUTSaved.Uniform.KeyNet
