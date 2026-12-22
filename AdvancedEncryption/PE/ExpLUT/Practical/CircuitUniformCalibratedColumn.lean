import PE.ExpLUT.Practical.CircuitUniformCalibratedSeeds
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Calibrated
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
variable {R : S → Setting J} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  {A : S → Input p}
  (bounds : ∀ t, Limits (R t).profile k)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}
include h L bounds

include W
def preimageR (o : Wires k G R) (a : InputW p G A) (d : Bits G (columnBits p) c) :
    Build G (columnFee p J.data.bits k) (Col p) (fun t =>
      (FiniteSampler.column (A t) (R t).profile (BlockSampler.generated (R t).profile (R t).bank (R t).z)).read (c t)) := by
  have len : seedLen p+roundLen p+FiniteSampler.width*(GPV.schedule p).length =
      columnBits p := by
    simp only [seedLen,roundLen,columnBits,db,Coordinate,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_fin,GPV.schedule_length h.alg,Params.mB]
    ring
  have szp (t : S) : (FiniteSampler.perturb (BlockSampler.generated (R t).profile (R t).bank (R t).z)
      (scheme (A t) (R t).profile)).size = seedLen p+roundLen p := by
    simp only [FiniteSampler.perturb,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead,
      FiniteSampler.Draw.rows,scheme,seedLen,roundLen]
    exact congrArg (fun n => n*FiniteSampler.width + Fintype.card (Coordinate p)*FiniteSampler.width)
      (Fintype.card_fin (p.mB*p.n))
  simp only [FiniteSampler.column,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead,
    FiniteSampler.Draw.map,Function.comp_apply,szp]
  apply Build.bind (perturbR h L bounds o a.2.1 (takeBits d (by omega))) scol
  intro D e y b
  obtain ⟨_,r,s⟩ := syndromeNet h (sinput e a) b D (Sub.refl _)
  apply before r
  apply mapBuild (transcriptNet h L W (o.inc (e.trans r.sub)) s ((dropBits d len).up (e.trans r.sub)))
  intro E l u w
  obtain ⟨_,q,v⟩ := digitsNet h L W (sv _ sz l s) w J.profile.ok E (Sub.refl _)
  have g := (r.sub.trans l).trans q.sub
  obtain ⟨_,o,j⟩ := stackNet h (sinput (e.trans g) a) (scol g b) v _ (Sub.refl _)
  exact ⟨_,q.seq o,j⟩
variable {r : ℕ}
open ExpLUTSaved.Uniform.KeyNet.Retry
def readR (o : Wires k G R) (a : InputW p G A) (d : Bits G (r*columnBits p) c) :
    Build G (readFee p J.data.bits k r) (Col p)
      (fun t => ColumnRetry.read h (R t).profile (BlockSampler.generated (R t).profile (R t).bank (R t).z) r (A t) (c t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  simp only [ColumnRetry.read,Extension.layer]
  apply firstNet scol (fun _ => ⟨fun _ => 0,fun _ _ => zc 0,fun _ _ => zc 0⟩)
    (columnSelect h)
  intro i D e
  exact check h (preimageR h L W bounds (o.inc e) (sinput e a) ((blockBits d i).up e))

end ExpLUTSaved.Uniform.Calibrated
