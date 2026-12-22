import PE.ExpLUT.Practical.CircuitUniformPinSize
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 300000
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

theorem key_bound {p : Params} {J : InputData p} (h : Fits p) {m k u : ℕ}
    {ρ : Request J k → Depth.EndKey.Run p} (x : Calibrated.KeyBody J k m u ρ) (y : Request J k) :
    Limits (key h x) (work h (Adjustable.initFee k+u))
      (width m (input h).bits (pinsCount J k)+work h (Adjustable.initFee k+u)) (keyCode h).bits :=
  limits_body (keyPlan h x) y

include H z j l
theorem classic_size : Short encBlock (fun i => classicBlock (H i) (z i) (L i)) (2*(3*d)) := by
  have a : PolyCost (fun i => keyBits (P i)) 0 := bounded H (fun p _ => keyBits p)
  have n : PolyCost (fun i => (input (H i)).bits) 0 := bounded H (fun _ h => (input h).bits)
  have o : PolyCost (fun i => (keyCode (H i)).bits) 0 := bounded H (fun _ h => (keyCode h).bits)
  unfold classicBlock
  exact Size.body
    (a.weaken (Nat.zero_le _)) (n.weaken (Nat.zero_le _)) (cost H l (classic_fee H j))
    (pins H l j) (o.weaken (Nat.zero_le _)) (fun i => key_bound (H i) (J := J i) (k := L i) (m := keyBits (P i))
    (u := classicCharge (P i) (J i).data.bits (J i).working)
    (ρ := fun d => Depth.EndKey.classic (H i) d.r.profile (generated d.r.profile d.r.bank d.r.z) d.g)
    (basic (H i) (z i) (L i)) (witness (z i) (L i)))

theorem index_size : Short encBlock (fun i => indexBlock (H i) (z i) (L i)) (2*(3*d)) := by
  have a : PolyCost (fun i => Batch.Indexed.size (P i)) 0 := bounded H (fun p _ => Batch.Indexed.size p)
  have n : PolyCost (fun i => (input (H i)).bits) 0 := bounded H (fun _ h => (input h).bits)
  have o : PolyCost (fun i => (keyCode (H i)).bits) 0 := bounded H (fun _ h => (keyCode h).bits)
  unfold indexBlock
  exact Size.body
    (a.weaken (Nat.zero_le _)) (n.weaken (Nat.zero_le _))
    (cost H l (total_fee H l 0 (anchor_fee H (precision H j) j)))
    (pins H l j) (o.weaken (Nat.zero_le _)) (fun i => key_bound (H i) (J := J i) (k := L i) (m := Extension.allocated (P i) 0)
    (u := totalCost (P i) (L i) 0 (anchorCharge (P i) (J i).data.bits (J i).working))
    (ρ := fun d => run (H i) d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a 0)
    (indexed (H i) (z i) (L i) 0) (witness (z i) (L i)))

theorem row_size (r : ℕ) :
    Short encBlock (fun i => rowBlock (H i) (z i) (L i) r) (2*(3*d)) := by
  have a : PolyCost (fun i => ColumnRetry.allocation (P i) r) 0 := bounded H (fun p _ => ColumnRetry.allocation p r)
  have n : PolyCost (fun i => (input (H i)).bits) 0 := bounded H (fun _ h => (input h).bits)
  have o : PolyCost (fun i => (keyCode (H i)).bits) 0 := bounded H (fun _ h => (keyCode h).bits)
  unfold rowBlock
  exact Size.body
    (a.weaken (Nat.zero_le _)) (n.weaken (Nat.zero_le _))
    (cost H l (total_fee H l 4 (retry_fee H (precision H j) j r)))
    (pins H l j) (o.weaken (Nat.zero_le _)) (fun i => key_bound (H i) (J := J i) (k := L i) (m := ColumnRetry.allocation (P i) r)
    (u := totalCost (P i) (L i) 4 (retryCharge (P i) (J i).data.bits (J i).working r))
    (ρ := fun d => retryRun (H i) d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a r)
    (retried (H i) (z i) (L i) r) (witness (z i) (L i)))

end Size
end ExpLUTSaved.Uniform.Portable
