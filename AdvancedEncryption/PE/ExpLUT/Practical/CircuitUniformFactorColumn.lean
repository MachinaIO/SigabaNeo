import PE.ExpLUT.Practical.CircuitUniformFactorSeeds
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Variable
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

open Param (Rotation Spectrum)
open FinitePE ExpLUTSaved.Uniform.Moving ExpLUTSaved.Uniform.DecNet
variable {Wgt : S → BlockSampler.Factors} {R : S → Rotation J} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : ∀ t, BlockSampler.Initialized J.profile (Wgt t)) {A : S → Input p}
  (bounds : ∀ t, Limits (R t).profile k)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}
include h L z bounds

include W
def preimageR (bank : Bank G Wgt) (o : Spectrum k G R) (a : InputW p G A) (d : Bits G (columnBits p) c) :
    Build G (columnCost p k) (Col p) (fun t =>
      (FiniteSampler.column (A t) (R t).profile (BlockSampler.generated J.profile (Wgt t) (z t))).read (c t)) := by
  have len : seedLen p+roundLen p+FiniteSampler.width*(GPV.schedule p).length =
      columnBits p := by
    simp only [seedLen,roundLen,columnBits,db,Coordinate,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_fin,GPV.schedule_length h.alg,Params.mB]
    ring
  have szp (t : S) : (FiniteSampler.perturb (BlockSampler.generated J.profile (Wgt t) (z t))
      (scheme (A t) (R t).profile)).size = seedLen p+roundLen p := by
    simp only [FiniteSampler.perturb,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead,
      FiniteSampler.Draw.rows,scheme,seedLen,roundLen]
    exact congrArg (fun n => n*FiniteSampler.width + Fintype.card (Coordinate p)*FiniteSampler.width)
      (Fintype.card_fin (p.mB*p.n))
  simp only [FiniteSampler.column,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead,
    FiniteSampler.Draw.map,Function.comp_apply,szp]
  apply Build.bind (perturbR h L z bounds bank o a.2.1 (takeBits d (by omega))) scol
  intro D e y b
  obtain ⟨_,r,s⟩ := syndromeNet h (sinput e a) b D (Sub.refl _)
  apply before r
  apply mapBuild (Variable.transcriptNet h L W z (bank.inc (e.trans r.sub)) s ((dropBits d len).up (e.trans r.sub)))
  intro E l u w
  obtain ⟨_,q,v⟩ := digitsNet h L W (sv _ sz l s) w J.profile.ok E (Sub.refl _)
  have g := (r.sub.trans l).trans q.sub
  obtain ⟨_,o,j⟩ := stackNet h (sinput (e.trans g) a) (scol g b) v _ (Sub.refl _)
  exact ⟨_,q.seq o,j⟩
def anchorsR (bank : Bank G Wgt) (o : Spectrum k G R) (a : PublicW p G K) (t : TrapW p G T) (w : Program p G F)
    (x : KeyW p G X) (d : Bits G (p.W*columnBits p) c) :
    Build G (anchorsCost p k) (Vec p.W (Col p)) (fun s =>
      (anchors h (R s).profile (BlockSampler.generated J.profile (Wgt s) (z s)) (K s) (T s) (F s) (X s)).read (c s)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  obtain ⟨_,r,b⟩ := evaluateNet h a zeroCT w G (Sub.refl _)
  apply before r
  unfold anchors
  apply drawFin scol (d.up r.sub)
  intro i D e m u
  obtain ⟨_,s,y⟩ := targetNet h ((publicParser h).stable r.sub a)
    (sv _ (sv _ (sv _ sz)) r.sub t) b (sKey r.sub x) i D e
  exact before s (preimageR h L W z bounds (bank.inc (r.sub.trans (e.trans s.sub))) (o.inc (r.sub.trans (e.trans s.sub))) y (u.up s.sub))

variable {r : ℕ}
open ExpLUTSaved.Uniform.KeyNet.Retry
def readR (bank : Bank G Wgt) (o : Spectrum k G R) (a : InputW p G A) (d : Bits G (r*columnBits p) c) :
    Build G (readCost p k r) (Col p)
      (fun t => ColumnRetry.read h (R t).profile (BlockSampler.generated J.profile (Wgt t) (z t)) r (A t) (c t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  simp only [ColumnRetry.read,Extension.layer]
  apply firstNet scol (fun _ => ⟨fun _ => 0,fun _ _ => zc 0,fun _ _ => zc 0⟩)
    (columnSelect h)
  intro i D e
  exact check h (preimageR h L W z bounds (bank.inc e) (o.inc e) (sinput e a) ((blockBits d i).up e))

def retryR (bank : Bank G Wgt) (o : Spectrum k G R) (a : PublicW p G K) (t : TrapW p G T) (w : Program p G F)
    (x : KeyW p G X) (d : Bits G (ColumnRetry.region p r) c) :
    Build G (rowCost p k r) (Vec p.W (Col p)) (fun s =>
      (ColumnRetry.rows h (R s).profile (BlockSampler.generated J.profile (Wgt s) (z s)) r (F s) (K s) (T s) (X s)).read (c s)) := by
  obtain ⟨_,l,b⟩ := evaluateNet h a zeroCT w G (Sub.refl _)
  apply before l
  unfold ColumnRetry.rows
  apply drawFin scol (d.up l.sub)
  intro i D e m u
  obtain ⟨_,s,y⟩ := targetNet h ((publicParser h).stable l.sub a)
    (sv _ (sv _ (sv _ sz)) l.sub t) b (sKey l.sub x) i D e
  exact before s (readR h L W z bounds (bank.inc (l.sub.trans (e.trans s.sub))) (o.inc (l.sub.trans (e.trans s.sub))) y (u.up s.sub))

end ExpLUTSaved.Uniform.Variable
