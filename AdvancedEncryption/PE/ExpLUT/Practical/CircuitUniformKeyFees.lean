import PE.ExpLUT.Practical.CircuitUniformNarrowGrowth
import PE.ExpLUT.Practical.CircuitUniformSlotSize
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

include H
include j in
theorem precision : PolyCost (fun i => (J i).working) d := by
  have a : PolyCost (fun i => ExpLUTSaved.KeyNet.profileBits (J i).profile) d :=
    j.mono fun i => (J i).cert.bits.ge
  have y : PolyCost (fun i => (J i).data.precision) d :=
    (publicPoly H a).mono fun i => (J i).cert.precision.le
  exact ((y.mul (cn 2)).weaken (by simp)).mono fun i => Public.smaller _ _ _ _

include l in
theorem cost {u : ℕ → ℕ} (c : PolyCost u (3*d)) :
    PolyCost (fun i => work (H i) (Adjustable.initFee (L i)+u i)) (3*d) := by
  have a := bounded H (fun p h => pkRead p+p.mBar*(p.tau*qRead p)+Depth.regCost p+
    verifyCost (input h).bits)
  exact ((a.add ((init_fee l).add c)).add (cn 1)).weaken (by simp)

include k w in
theorem anchor_fee :
    PolyCost (fun i => anchorCharge (P i) (D i) (K i)) (3*d) := by
  have a := bounded H (fun p _ => targetCost p)
  exact (polyRows (ExpLUTSaved.dimensions H).W (a.add (columns H k w))).weaken (by simp)

include j in
theorem classic_fee :
    PolyCost (fun i => classicCharge (P i) (J i).data.bits (J i).working) (3*d) := by
  have a := anchor_fee H (precision H j) j
  have b := bounded H (fun p _ => checkedCost p)
  have d' := ExpLUTSaved.dimensions H
  have sh : PolyCost (fun i => CDT.shift (Noise.params (KeyNet.noise (P i) factors))) d := by
    apply j.mono
    intro i
    change CDT.shift (Noise.params ⟨(P i).sigma,fun _ => 0,some (P i).keyCutoff⟩) ≤ _
    unfold KeyNet.Data.bits KeyNet.Data.scaleBits
    omega
  have g := gaussian (B := fun i => KeyNet.noise (P i) factors) sh
    ((bounded H (fun p _ => SetupNet.small p)).weaken (Nat.zero_le d))
  have e := polyRows (bounded H (fun p _ => p.keyLength)) (polyRows d'.n g)
  exact ((e.add ((a.add b).add (cn 1))).add (cn 1)).weaken (by simp)

include l in
theorem total_fee (r : ℕ) {u : ℕ → ℕ} (c : PolyCost u (3*d)) :
    PolyCost (fun i => Adjustable.totalCost (P i) (L i) r (u i)) (3*d) := by
  have b := bounded H (fun p _ => checkedCost p)
  exact (((slots_fee H l r).add ((c.add b).add (cn 1))).add (cn 1)).weaken (by simp)

include k w in
theorem retry_fee (r : ℕ) :
    PolyCost (fun i => retryCharge (P i) (D i) (K i) r) (3*d) := by
  have a := bounded H (fun p _ => targetCost p)
  have b := bounded H (fun p _ => checkCost p p.mB)
  have c := bounded H (fun p _ => KeyNet.selectCost p)
  have f := (((columns H k w).add b).add (cn 1)).add (cn 1)
  exact (polyRows (ExpLUTSaved.dimensions H).W (a.add ((cn r).mul (f.add c)))).weaken (by simp)

include k w l in
theorem row_fee : PolyCost (fun i => testBudget (H i) (L i) (D i) (K i)) (3*d) := by
  have a := bounded H (fun p h => pkRead p+p.mBar*(p.tau*qRead p)+Depth.regCost p+
    verifyCost (input h).bits)
  have b := bounded H (fun p _ => checkCost p p.mB)
  have c := bounded H (fun p _ => targetCost p)
  have f := ((c.add (((columns H k w).add b).add (cn 1))).add (cn 1)).add (cn 1)
  exact ((a.add ((init_fee l).add (slots_fee H l 4))).add
    ((ExpLUTSaved.dimensions H).W.mul f)).weaken (by simp)

include l in
theorem pick_fee : PolyCost (fun i => Adjustable.initFee (L i)+
    Extension.slots (P i)*Adjustable.slotCost (P i) (L i)) (3*d) :=
  ((init_fee l).add ((bounded H (fun p _ => Extension.slots p)).mul (slot_fee H l))).weaken
    (by simp)

end Size
end ExpLUTSaved.Uniform.Portable
