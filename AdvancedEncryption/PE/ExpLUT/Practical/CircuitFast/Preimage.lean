import PE.ExpLUT.Practical.CircuitFast.Draw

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
def columnCost (p : Params) (k d : ℕ) :=
  perturbCost p k d+(syndromeCost p+(stepsCost p k+finalCost p k))+1

include h L W z
theorem preimageNet (a : InputW p G A) (tape : Bits G (columnBits p) c) :
    Build G (columnCost p k d) (Col p) (fun t =>
      (FastTransform.rawColumn d (A t) P (BlockSampler.generated P f z)).read (c t)) := by
  have len : seedLen p+roundLen p+FiniteSampler.width*(GPV.schedule p).length =
      columnBits p := by
    simp only [seedLen,roundLen,columnBits,db,Coordinate,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_fin,GPV.schedule_length h.alg,Params.mB]
    ring
  have szp (t : S) : (FiniteSampler.perturb (BlockSampler.generated P f z)
      (FastTransform.rawScheme d (A t) P)).size = seedLen p+roundLen p := by
    simp only [FiniteSampler.perturb,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead,
      FiniteSampler.Draw.rows,FastTransform.rawScheme,FastTransform.fastScheme,scheme,seedLen,roundLen]
    exact congrArg (fun n => n*FiniteSampler.width + Fintype.card (Coordinate p)*FiniteSampler.width)
      (Fintype.card_fin (p.mB*p.n))
  simp only [FastTransform.rawColumn,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead,
    FiniteSampler.Draw.map,Function.comp_apply,szp]
  apply Build.bind (perturbNet h L z d a.2.1 (takeBits tape (by omega))) scol
  intro D e y b
  obtain ⟨_,r,s⟩ := syndromeNet h (sinput e a) b D (Set.Subset.refl _)
  apply before r
  apply mapBuild (transcriptNet h L W z s ((dropBits tape len).up (e.trans r.sub)))
  intro E l u w
  obtain ⟨_,q,v⟩ := digitsNet h L W (sv _ sz l s) w P.ok E (Set.Subset.refl _)
  have g := (r.sub.trans l).trans q.sub
  obtain ⟨_,o,j⟩ := stackNet h (sinput (e.trans g) a) (scol g b) v _ (Set.Subset.refl _)
  exact ⟨_,q.seq o,j⟩


end
end ExpLUTSaved.KeyNet.Fast
