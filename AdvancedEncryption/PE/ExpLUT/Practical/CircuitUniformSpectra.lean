import PE.ExpLUT.Practical.CircuitUniformEmbedding
/-! White-seed transform and the inverse embedding read the same input roots. -/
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

open scoped ComplexConjugate
variable {A : S → Input p} {X : S → Fin (p.mB*p.n) → ZMod (2*J.data.seedCut+1)}
  {R : S → Rotation J}

variable (L : Limits J.profile k) (h : FinitePE.Fits p) (bounds : ∀ t, Limits (R t).profile k)
include L h bounds
def upperR (o : Spectrum k G R) (w : TrapW p G (fun t => (A t).T)) (x : SeedW J G X)
    (j : Fin p.n) (a : Fin p.mBar) :
    CP G (offlineCost p k+upperCost p k) (upperWidth p k)
      (fun t => transformed (A t) (R t).profile (X t) (.inl a) j) := by
  intro D e
  obtain ⟨E,r,f⟩ := offlineR L bounds (o.inc e) h (A := A) (sv _ (sv _ (sv _ sz)) e w) j
  have z := sv _ sz (e.trans r.sub) x
  have v := sv _ (sv _ (sv _ sz)) (e.trans r.sub) w
  have cr : RealW k E (fun _ => cross J.profile) := rStatic
    J.cert.cross (L.coeff _ (by simp))
  have part : CP E (upperCost p k) (upperWidth p k)
      (fun t => transformed (A t) (R t).profile (X t) (.inl a) j) := by
    simp only [transformed,rot_bits,L.precision]
    apply cAdd
    · apply cScale _ (rv cr)
      apply cSum
      intro i
      exact cTimes (blockR L.toStatic (o.inc (e.trans r.sub)) h v j i a) (whiteR L.toStatic (o.inc (e.trans r.sub)) z (.inr i) j)
    apply cSum
    intro i
    exact cTimes (scaledNet f i a) (whiteR L.toStatic (o.inc (e.trans r.sub)) z (.inl i) j)
  obtain ⟨_,s,y⟩ := part E (Sub.refl _)
  exact ⟨_,r.seq s,y⟩

def transR (o : Spectrum k G R) (w : TrapW p G (fun t => (A t).T)) (x : SeedW J G X)
    (i : SpectralSampler.Row p) (j : Fin p.n) :
    CP G (transCost p k) (transWidth p k)
      (fun t => transformed (A t) (R t).profile (X t) i j) := by
  intro D e
  cases i with
  | inl a =>
    obtain ⟨_,r,y⟩ := upperR L h bounds o w x j a D e
    exact ⟨_,r.weaken (Nat.le_add_right _ _),y.expand (le_max_left _ _)⟩
  | inr l =>
    have br : RealW k G (fun _ => bottomRoot J.profile) := rStatic
      J.cert.bottom (L.coeff _ (by simp))
    obtain ⟨_,r,y⟩ := cScale (whiteR L.toStatic o x (.inr l) j) (rv br) D e
    simp only [transformed,rot_bits,L.precision]
    exact ⟨_,r.weaken (Nat.le_add_left _ _),y.expand (le_max_right _ _)⟩

def centerR (o : Spectrum k G R) (w : TrapW p G (fun t => (A t).T)) (x : SeedW J G X)
    (i : Coordinate p) :
    Σ H, Plan G H (centerCost p k) ×' Σ x, I (centerWidth p k) H x ×'
      ∀ t, x t = centers (A t) (R t).profile (X t) i := by
  have f : CP G (invCost p k) (centerWidth p k) (fun t => ∑ j, LDL.times 64 (conj ((R t).profile.roots j i.2))
    (transformed (A t) (R t).profile (X t) i.1 j)) :=
    cSum (fun j => cTimes (adjC (cv (o j i.2))) (transR L h bounds o w x i.1 j))
  obtain ⟨D,b1,y⟩ := f G (Sub.refl _)
  obtain ⟨a,v,g⟩ := y.1
  have hn : (p.n : ℤ).natAbs < 2^centerWidth p k := by
    rw [Int.natAbs_natCast]
    exact p.n.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  obtain ⟨_,r,z⟩ := divideI v (iconst p.n hn)
  refine ⟨_,b1.seq r,_,z,fun t => ?_⟩
  symm
  simp only [centers,rot_bits,L.precision]
  change trunc ((_ : ℂ).re / p.n * 2^64) = _
  dsimp only at g
  rw [←g,←trunc_div (a t) p.n (by exact_mod_cast h.hn.ne')]
  unfold decode
  push_cast
  congr 1
  field_simp

end ExpLUTSaved.Uniform.Param
