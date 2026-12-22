import PE.ExpLUT.Practical.CircuitUniformShapeSize
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}

namespace Size
variable {a b c d e : ℕ} {m n r u v : ℕ → ℕ}
local notation "cn" => PolyCost.const

open FinitePE
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.KeyNet.Bounds
open Moving
variable {P : ℕ → Params} (H : ∀ i, FinitePE.Fits (P i))
  {K D : ℕ → ℕ} (k : PolyCost K d) (w : PolyCost D d)

open Calibrated (anchorCharge retryCharge classicCharge probeCharge testBudget)
open Depth.EndKey (input work)
open BlockSampler
variable {J : ∀ i, InputData (P i)} {f : ℕ → Factors} (z : ∀ i, Initialized (J i).profile (f i))
    {L : ℕ → ℕ} (l : PolyCost L d) (j : PolyCost (fun i => (J i).data.bits) d)

open Calibrated (key basic indexed retried pickTest rowTest keyPlan Request prefixSize choiceCount spread)
open Depth.EndKey (run retryRun)
open Adjustable (totalCost)
open Param (Rotation)

open RationalTape (Job describe encLayout encWork)
open RationalTape.Job (ratioBits)
variable (trap : PolyCost (fun i => scale (P i).sigmaT) d)
  (err : PolyCost (fun i => scale (P i).sigmaChi) d)
  {X : ∀ i, Job (J i) (L i)}

include H l j
theorem layout_size (sig : PolyCost (fun i => ratioBits (P i).sigma) d) :
    Short encLayout (fun i => describe (P i) (J i).data.bits (L i)) d := by
  have a := bounded H (fun p _ => (encNat p.betaG).length)
  have b := bounded H (fun p _ => (encList encNat p.qPrimes).length)
  have c := bounded H (fun p _ => p.digitsPerLimb)
  have x : Short RationalTape.encRatio (fun i => RationalTape.pair (P i).sigma) d := by
    simpa only [Short,RationalTape.encRatio,RationalTape.pair,length_encPair,
      length_encIntBin,encNat_apply,Nat.size_eq_bits_len,ratioBits] using sig
  have y : Short encNat (fun i => (P i).betaG) d := a.weaken (Nat.zero_le _)
  have u : Short (encList encNat) (fun i => (P i).qPrimes) d := b.weaken (Nat.zero_le _)
  exact pair (pair ((unary (ExpLUTSaved.dimensions H).n).raise (Nat.zero_le _))
    (pair ((unary c).raise (Nat.zero_le _)) (pair y u))) (pair x (pair (unary j) (unary l)))

include trap err z in
theorem length {t : ℕ → ℕ} (s : ∀ i, Request (J i) (L i)) (x : ℕ → Query)
    (ht : PolyCost t d) (hr : PolyCost (fun i => (x i).2.2) d) :
    Short encSource (fun i => source (H i) (z i) (t i) (s i) (x i)) (6*d) := by
  have b := ((cn 2).mul (prefix_fee H l j)).add (cn (2*(70*64)))
  have c := ((b.add (cn (2*(70*64)))).add hr).add (cn 21)
  have g : Short Calibrated.encTask (fun i => Calibrated.input (t i) (s i) (x i)) d :=
    (((((cn 2).mul ht).add (cn 1)).add c).weaken (by simp)).mono
      (fun i => (Calibrated.input_length (t := t i) (s i) (x i)).le)
  exact pair (shape_size H z l j trap err) (g.raise (by omega))

omit H j in
theorem work_size
    (turns : PolyCost (fun i => (X i).turns) d)
    (depth : PolyCost (fun i => (X i).depth) d)
    (raw : PolyCost (fun i => (X i).d.spec.a.raw.size) d)
    (count : PolyCost (fun i => (X i).query.2.2) d)
    (gadget : PolyCost (fun i => ratioBits (X i).gadget) d)
    (rounding : PolyCost (fun i => ratioBits (X i).rounding) d) :
    Short encWork (fun i => (X i).args) d := by
  have c := ((cn 64).add l).add (cn (70*64+40))
  have b := (cn 8).mul ((((((turns.add depth).add raw).add count).add gadget).add rounding).add c)
  apply (b.weaken (b := d) (by simp)).mono
  intro i
  have a := Nat.size_le.mpr (X i).d.spec.step
  have j := Nat.size_le.mpr (X i).d.spec.limit
  change (X i).publicTape.length ≤ _
  rw [Job.length_eq,Job.payloadSize]
  unfold Adjustable.len at a j
  omega

include z trap err in
theorem raw_length
    (sig : PolyCost (fun i => ratioBits (P i).sigma) d)
    (turns : PolyCost (fun i => (X i).turns) d)
    (depth : PolyCost (fun i => (X i).depth) d)
    (rawBits : PolyCost (fun i => (X i).d.spec.a.raw.size) d)
    (count : PolyCost (fun i => (X i).query.2.2) d)
    (gadget : PolyCost (fun i => ratioBits (X i).gadget) d)
    (rounding : PolyCost (fun i => ratioBits (X i).rounding) d) :
    Short encRaw (fun i => raw (H i) (z i) (X i).depth (X i).d (X i).gadget (X i).rounding
      (X i).turns (X i).query) (6*d) :=
  pair (pair (shape_size H z l j trap err) ((layout_size H l j sig).raise (by omega)))
    ((work_size l (X := X) turns depth rawBits count gadget rounding).raise (by omega))

end Size
end ExpLUTSaved.Uniform.Portable
