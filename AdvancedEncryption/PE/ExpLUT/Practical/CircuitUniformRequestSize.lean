import PE.ExpLUT.Practical.CircuitUniformAutomatic
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace RationalTape.Auto
open Turing.MultiTapeTM
open Portable (Shape encShape applyShape apply_pt shape)
open Portable.Size (Short bounded scale shape_size)
open BlockSampler FinitePE
open ExpLUTSaved.Uniform.KeyNet (InputData)
open Virtual (Certified staged)
open Job (ratioBits)
local notation "cn" => PolyCost.const
variable {P : ℕ → Params} (H : ∀ i, Fits (P i)) {d : ℕ}
  {J : ∀ i, InputData (P i)} {f : ℕ → Factors} (z : ∀ i, Initialized (J i).profile (f i))
  {L : ℕ → ℕ} {X : ∀ i, Job (J i) (L i)}
  (a : ∀ i, Sized (X i)) (s : PolyCost (fun i => (publicWord (X i)).length) d)

def draftSize (p : Params) (m : ℕ) :=
  2*(2*p.n+1+(2*p.digitsPerLimb+1+(2*p.betaG.size+1+(encList encNat p.qPrimes).length)))+1+
    (2*ratioBits p.sigma+1+m.size)

theorem draft_length (p : Params) (m : ℕ) :
    (encDraft (draft p m)).length = draftSize p m := by
  simp only [draftSize,draft,encDraft,encRatio,pair,ratioBits,length_encPair,length_encIntBin,
    encNat_apply,Nat.size_eq_bits_len,encUnary_apply,List.length_replicate]

theorem full_length {p : Params} {j : InputData p} {l : ℕ} (x : Job j l) :
    (publicWord x).length = 2*draftSize p j.data.seedCut+1+x.payloadSize := by
  rw [publicWord,request,encInput,length_encPair]
  change 2*(encDraft (draft p j.data.seedCut)).length+1+x.publicTape.length = _
  rw [draft_length,Job.length_eq]

structure Growth (P : ℕ → Params) (J : ∀ i, InputData (P i)) (L : ℕ → ℕ)
    (X : ∀ i, Job (J i) (L i)) (d : ℕ) : Prop where
  trap : PolyCost (fun i => ratioBits (P i).sigmaT) d
  err : PolyCost (fun i => ratioBits (P i).sigmaChi) d
  sigma : PolyCost (fun i => ratioBits (P i).sigma) d
  seed : PolyCost (fun i => (J i).data.seedCut.size) d
  turns : PolyCost (fun i => (X i).turns) d
  depth : PolyCost (fun i => (X i).depth) d
  rawBits : PolyCost (fun i => (X i).d.spec.a.raw.size) d
  step : PolyCost (fun i => (X i).d.spec.a.step.size) d
  cutoff : PolyCost (fun i => (X i).d.spec.a.cutoff.size) d
  count : PolyCost (fun i => (X i).query.2.2) d
  gadget : PolyCost (fun i => ratioBits (X i).gadget) d
  rounding : PolyCost (fun i => ratioBits (X i).rounding) d

include H in
theorem input_size (g : Growth P J L X d) :
    PolyCost (fun i => (publicWord (X i)).length) d := by
  have k : PolyCost (fun i => 2*(2*(P i).n+1+(2*(P i).digitsPerLimb+1+
      (2*(P i).betaG.size+1+(encList encNat (P i).qPrimes).length)))+1) 0 := bounded H (fun p _ => 2*(2*p.n+1+(2*p.digitsPerLimb+1+
    (2*p.betaG.size+1+(encList encNat p.qPrimes).length)))+1)
  have j := k.add ((((cn 2).mul g.sigma).add (cn 1)).add g.seed)
  have f := ((((((g.depth.add g.count).add g.turns).add g.rawBits).add g.step).add g.cutoff).add
    g.gadget).add g.rounding
  have b := (cn 8).mul ((j.add f).add (cn (70*64+40)))
  apply (b.weaken (b := d) (by simp)).mono
  intro i
  rw [full_length,draftSize,Job.payloadSize]
  omega

include a s
theorem field_size : PolyCost L d := by
  apply s.mono
  intro i
  have := (a i).step
  rw [full_length,Job.payloadSize]
  omega

include H in
theorem width_size : PolyCost (fun i => (J i).data.bits) d := by
  have c : PolyCost (fun i => 400 + SetupNet.small (P i) + 2*ExpLUTSaved.KeyNet.gpvWidth (P i)) 0 :=
    bounded H (fun p _ => 400 + SetupNet.small p + 2*ExpLUTSaved.KeyNet.gpvWidth p)
  have t := ((c.add ((cn 16).mul s)).add (cn 1000)).weaken (b := d) (by simp)
  apply t.mono
  intro i
  let x := X i
  rw [(a i).data,x.agree]
  apply (bits (H i)).trans
  have h := raw_bits (P i).sigma
  have u := raw_bits x.gadget
  have v := raw_bits x.rounding
  rw [full_length,Job.payloadSize,draftSize]
  dsimp only [x] at *
  omega

end RationalTape.Auto
end ExpLUTSaved.Uniform
