import PE.ExpLUT.Practical.CircuitUniformCalibratedRows
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

namespace Calibrated
open Adjustable (initFee prepare slotCost slot totalCost slotFees slots readKey)
open Depth
open Depth.EndKey (Run input projection anchors attempts classic run retryRun work)
open PreimageSampling SpectralSampler BlockSampler
open ExpLUTSaved.Uniform.SetupNet (small large)
open ExpLUTSaved.Uniform.KeyNet

open Param (Rotation Spectrum)
open Variable (Bank Header)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
variable {J : InputData p} {k : ℕ}

open Param (init pins install body body_correct)
variable {m : ℕ} {f : BlockSampler.Factors} (z : BlockSampler.Initialized J.profile f)

open Batch (Call once)
open Batch.Macro (book unfoldBook)
open Param (setTest)
def baseCall (k : ℕ) (bs : List Bool) : Call :=
  (once (keyBits p) (input h).bits
    (install (keyBits p) (input h).bits bs (key h (J := J) (k := k) (m := keyBits p)
      (u := classicCharge p J.data.bits J.working)
      (ρ := fun d => EndKey.classic h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.g) (basic h z k))),0)

def iCall (k : ℕ) (bs : List Bool) (r : ℕ) : Call :=
  (book (Batch.Indexed.size p) (Batch.Indexed.front p)
    (setTest bs (pickTest h J k (input h).bits).test)
    (install (Batch.Indexed.size p) (input h).bits bs (key h (J := J) (k := k) (m := Extension.allocated p 0)
      (u := totalCost p k 0 (anchorCharge p J.data.bits J.working))
      (ρ := fun d => run h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a 0) (indexed h z k 0)))
    (Batch.Indexed.coeffs p),r)

def zeroCall (k : ℕ) (bs : List Bool) : Call :=
  (once (ColumnRetry.allocation p 0) (input h).bits
    (install (ColumnRetry.allocation p 0) (input h).bits bs (key h (J := J) (k := k) (m := ColumnRetry.allocation p 0)
      (u := totalCost p k 4 (retryCharge p J.data.bits J.working 0))
      (ρ := fun d => retryRun h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a 0) (retried h z k 0))),0)

def pCall (k : ℕ) (bs : List Bool) (r : ℕ) : Call :=
  (book (Batch.Rows.size p) (Batch.Rows.gap p) (setTest bs (rowTest h z k).test)
    (install (Batch.Rows.size p) (input h).bits bs (key h (J := J) (k := k) (m := ColumnRetry.allocation p 1)
      (u := totalCost p k 4 (retryCharge p J.data.bits J.working 1))
      (ρ := fun d => retryRun h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a 1) (retried h z k 1))) (Batch.Rows.coeffs p),r)

def rCall (k : ℕ) (bs : List Bool) (r : ℕ) : Call :=
  if r = 0 then zeroCall h z k bs else pCall h z k bs (r-1)

variable (d : Request J k)
theorem baseCall_ok :
    View.Uses h (master h)
      (EndKey.stage h (keyBits p) (EndKey.classic h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.g))
      (baseCall h z k (Param.bits Request.wire d)) := by
  apply EndKey.via
  unfold baseCall
  dsimp only
  rw [once_stream]
  exact ⟨_,(key_ok h (J := J) (k := k) (m := keyBits p)
      (u := classicCharge p J.data.bits J.working)
      (ρ := fun d => EndKey.classic h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.g) (basic h z k) d),rfl⟩

theorem iCall_ok (r : ℕ) :
    View.Uses h (master h)
      (EndKey.stage h (Extension.allocated p r) (run h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a r))
      (iCall h z k (Param.bits Request.wire d) r) := by
  apply EndKey.via
  unfold iCall
  dsimp only
  rw [Batch.Macro.unfold_eq,Batch.Indexed.placements,Batch.Indexed.total]
  have b := Adjustable.index_step (J := d.r.pack) (z := d.r.z) h d.spec.a
    (k := applyKey h (Batch.Indexed.size p) (key h (J := J) (k := k) (m := Extension.allocated p 0)
      (u := totalCost p k 0 (anchorCharge p J.data.bits J.working))
      (ρ := fun d => run h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a 0) (indexed h z k 0)) d) ((pickTest h J k (input h).bits).ok d)

  exact ⟨_,(b (key_ok h (J := J) (k := k) (m := Extension.allocated p 0)
      (u := totalCost p k 0 (anchorCharge p J.data.bits J.working))
      (ρ := fun d => run h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a 0) (indexed h z k 0) d) r),rfl⟩

theorem rCall_ok (r : ℕ) :
    View.Uses h (master h)
      (EndKey.stage h (ColumnRetry.allocation p r) (retryRun h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a r))
      (rCall h z k (Param.bits Request.wire d) r) := by
  apply EndKey.via
  unfold rCall
  cases r with
  | zero =>
    rw [ite_eq_left rfl]
    dsimp only [zeroCall]
    rw [once_stream]
    exact ⟨_,(key_ok h (J := J) (k := k) (m := ColumnRetry.allocation p 0)
      (u := totalCost p k 4 (retryCharge p J.data.bits J.working 0))
      (ρ := fun d => retryRun h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a 0) (retried h z k 0) d),rfl⟩
  | succ r =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    dsimp only [pCall,Nat.succ_sub_one]
    rw [Batch.Macro.unfold_eq,Batch.Rows.placements,Batch.Rows.total]
    have b := EndKey.row_step (J := d.r.pack) h d.spec.a d.r.z
      (k := applyKey h (Batch.Rows.size p) (key h (J := J) (k := k) (m := ColumnRetry.allocation p 1)
      (u := totalCost p k 4 (retryCharge p J.data.bits J.working 1))
      (ρ := fun d => retryRun h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a 1) (retried h z k 1)) d) ((rowTest h z k).ok d)

    exact ⟨_,(b (key_ok h (J := J) (k := k) (m := ColumnRetry.allocation p 1)
      (u := totalCost p k 4 (retryCharge p J.data.bits J.working 1))
      (ρ := fun d => retryRun h d.r.profile (generated d.r.profile d.r.bank d.r.z) d.spec.a 1) (retried h z k 1) d) r),rfl⟩

end Calibrated
end ExpLUTSaved.Uniform
