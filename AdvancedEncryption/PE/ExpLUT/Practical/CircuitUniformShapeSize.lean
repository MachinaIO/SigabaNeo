import PE.ExpLUT.Practical.CircuitUniformKeySize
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

include H l j
theorem pick_size :
    Short encProbe (fun i => probe (pickTest (H i) (J i) (L i) (input (H i)).bits).test)
      (2*(3*d)) := by
  have a : PolyCost (fun i => Batch.Indexed.size (P i)) 0 := bounded H (fun p _ => Batch.Indexed.size p)
  have n : PolyCost (fun i => (input (H i)).bits) 0 := bounded H (fun _ h => (input h).bits)
  exact check (a.weaken (Nat.zero_le _)) (n.weaken (Nat.zero_le _)) (pick_fee H l)
    (pins H l j) (fun i => limits_probe (pickTest (H i) (J i) (L i) (input (H i)).bits))

include z
theorem test_size :
    Short encProbe (fun i => probe (rowTest (H i) (z i) (L i)).test) (2*(3*d)) := by
  have a : PolyCost (fun i => Batch.Rows.size (P i)) 0 := bounded H (fun p _ => Batch.Rows.size p)
  have n : PolyCost (fun i => (input (H i)).bits) 0 := bounded H (fun _ h => (input h).bits)
  exact check (a.weaken (Nat.zero_le _)) (n.weaken (Nat.zero_le _)) (row_fee H (precision H j) j l)
    (pins H l j) (fun i => limits_probe (rowTest (H i) (z i) (L i)))

theorem tests_size :
    Short encSchedules (fun i => tests (H i) (z i) (L i)) (2*(3*d)) := by
  have a := bounded H (fun p _ => Batch.Indexed.front p)
  have b := bounded H (fun p _ => Batch.Rows.gap p)
  have c := bounded H (fun p _ => columnBits p)
  unfold tests
  exact pair ((unary a).raise (Nat.zero_le _)) (pair ((unary b).raise (Nat.zero_le _))
    (pair ((unary c).raise (Nat.zero_le _)) (pair (pick_size H l j) (test_size H z l j))))

theorem key_size :
    Short encKey (fun i => keyShape (H i) (z i) (L i)) (2*(3*d)) := by
  unfold keyShape
  exact pair ((master_size H).raise (Nat.zero_le _)) (pair (tests_size H z l j)
    (pair (classic_size H z l j) (pair (row_size H z l j 0)
      (pair (index_size H z l j) (row_size H z l j 1)))))

theorem shape_size (trap : PolyCost (fun i => scale (P i).sigmaT) d)
    (err : PolyCost (fun i => scale (P i).sigmaChi) d) :
    Short encShape (fun i => shape (H i) (z i) (L i)) (6*d) := by
  unfold shape
  exact pair ((setup_size H trap).raise (by omega)) (pair ((enc_size H err).raise (by omega))
    (pair ((dec_size H).raise (Nat.zero_le _)) (pair ((cipher_size H).raise (Nat.zero_le _))
      ((key_size H z l j).raise (by omega)))))

end Size
end ExpLUTSaved.Uniform.Portable
