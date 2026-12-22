import PE.ExpLUT.Practical.CircuitUniformAnchorBody

/-! Whole-column rejection with a public spectral table, including the
zero-attempt case. -/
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

variable {r : ℕ}
open ExpLUTSaved.Uniform.KeyNet.Retry
include W
def readR (o : Spectrum k G R) (a : InputW p G A) (d : Bits G (r*columnBits p) c) :
    Build G (readCost p k r) (Col p)
      (fun t => ColumnRetry.read h (R t).profile (BlockSampler.generated J.profile f z) r (A t) (c t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  simp only [ColumnRetry.read,Extension.layer]
  apply firstNet scol (fun _ => ⟨fun _ => 0,fun _ _ => zc 0,fun _ _ => zc 0⟩)
    (columnSelect h)
  intro i D e
  exact check h (preimageR h L W z bounds (o.inc e) (sinput e a) ((blockBits d i).up e))

def retryR (o : Spectrum k G R) (a : PublicW p G K) (t : TrapW p G T) (w : Program p G F)
    (x : KeyW p G X) (d : Bits G (ColumnRetry.region p r) c) :
    Build G (rowCost p k r) (Vec p.W (Col p)) (fun s =>
      (ColumnRetry.rows h (R s).profile (BlockSampler.generated J.profile f z) r (F s) (K s) (T s) (X s)).read (c s)) := by
  obtain ⟨_,l,b⟩ := evaluateNet h a zeroCT w G (Sub.refl _)
  apply before l
  unfold ColumnRetry.rows
  apply drawFin scol (d.up l.sub)
  intro i D e m u
  obtain ⟨_,s,y⟩ := targetNet h ((publicParser h).stable l.sub a)
    (sv _ (sv _ (sv _ sz)) l.sub t) b (sKey l.sub x) i D e
  exact before s (readR h L W z bounds (o.inc (l.sub.trans (e.trans s.sub))) y (u.up s.sub))

end ExpLUTSaved.Uniform.Param
