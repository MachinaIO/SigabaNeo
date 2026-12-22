import PE.ExpLUT.Practical.CircuitUniformProjectedRetry
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

namespace EndKey
open PreimageSampling SpectralSampler BlockSampler
open ExpLUTSaved.Uniform.SetupNet (small large)
open ExpLUTSaved.Uniform.KeyNet

open Param (Rotation Spectrum)
open Variable (Bank Header)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
variable {J : InputData p} {k : ℕ}

open Param (init pins install body body_correct)
variable {m : ℕ} {f : BlockSampler.Factors}
open Batch.Rows (Elem ext pos size loc ext_pick pos_1 pos_pick ext_best)
open Batch (Flags Tests schedule schedule_run best best_block slice_block)
open Cslib.Probability
variable (a : Extension.Profile) (z : BlockSampler.Initialized J.profile f)

open Batch (Call once)
open Batch.Macro (book unfoldBook)
open Param (setTest)

theorem via {ρ : Run p} {c : Call}
    (e : ∃ k : Kernel, Correct k (stage h m ρ) ∧ unfoldBook c.1 c.2 = k.stream m (input h).bits) :
    View.Uses h (master h) (stage h m ρ) c := by
  refine ⟨rfl,?_,e⟩
  intro x w ne
  simp only [stage,FinitePE.stage,invalid (input h) x ne,Option.bind]
  rfl

def static (bs : List Bool) : Call :=
  (once (keyBits p) (input h).bits
    (install (keyBits p) (input h).bits bs (key h (J := J) (m := keyBits p)
      (u := classicFee p J.data.precision)
      (ρ := fun d => classic h d.rot.profile (generated J.profile d.f d.z) d.g) (classical h z))),0)

def iCall (bs : List Bool) (r : ℕ) : Call :=
  (book (Batch.Indexed.size p) (Batch.Indexed.front p)
    (Batch.Indexed.probes h a (input h).bits).test
    (install (Batch.Indexed.size p) (input h).bits bs (key h (J := J) (m := Extension.allocated p 0)
      (u := indexedFee p J.data.precision a 0)
      (ρ := fun d => run h d.rot.profile (generated J.profile d.f d.z) a 0) (indexed h z a 0)))
    (Batch.Indexed.coeffs p),r)

def zeroCall (bs : List Bool) : Call :=
  (once (ColumnRetry.allocation p 0) (input h).bits
    (install (ColumnRetry.allocation p 0) (input h).bits bs (key h (J := J) (m := ColumnRetry.allocation p 0)
      (u := retryFee p J.data.precision a 0)
      (ρ := fun d => retryRun h d.rot.profile (generated J.profile d.f d.z) a 0) (retried h z a 0))),0)

def pCall (bs : List Bool) (r : ℕ) : Call :=
  (book (Batch.Rows.size p) (Batch.Rows.gap p) (setTest bs (probes h a z).test)
    (install (Batch.Rows.size p) (input h).bits bs (key h (J := J) (m := ColumnRetry.allocation p 1)
      (u := retryFee p J.data.precision a 1)
      (ρ := fun d => retryRun h d.rot.profile (generated J.profile d.f d.z) a 1) (retried h z a 1))) (Batch.Rows.coeffs p),r)

def rCall (bs : List Bool) (r : ℕ) : Call :=
  if r = 0 then zeroCall h a z bs else pCall h a z bs (r-1)

variable (d : Header J)
theorem static_ok :
    View.Uses h (master h)
      (stage h (keyBits p) (classic h d.rot.profile (generated J.profile d.f d.z) d.g))
      (static h z (Param.bits Header.wire d)) := by
  apply via
  unfold static
  dsimp only
  rw [once_stream]
  exact ⟨_,(key_ok h (J := J) (m := keyBits p)
      (u := classicFee p J.data.precision)
      (ρ := fun d => classic h d.rot.profile (generated J.profile d.f d.z) d.g) (classical h z) d),rfl⟩

theorem iCall_ok (r : ℕ) :
    View.Uses h (master h)
      (stage h (Extension.allocated p r) (run h d.rot.profile (generated J.profile d.f d.z) a r))
      (iCall h a z (Param.bits Header.wire d) r) := by
  apply via
  unfold iCall
  dsimp only
  rw [Batch.Macro.unfold_eq,Batch.Indexed.placements,Batch.Indexed.total]
  have b := index_step (J := d.rot.pack) h a (d.rot.ok d.z)
    (k := applyKey h (Batch.Indexed.size p) (key h (J := J) (m := Extension.allocated p 0)
      (u := indexedFee p J.data.precision a 0)
      (ρ := fun d => run h d.rot.profile (generated J.profile d.f d.z) a 0) (indexed h z a 0)) d)
  rw [Rotation.gen d.rot d.z,Rotation.compat] at b
  exact ⟨_,(b (key_ok h (J := J) (m := Extension.allocated p 0)
      (u := indexedFee p J.data.precision a 0)
      (ρ := fun d => run h d.rot.profile (generated J.profile d.f d.z) a 0) (indexed h z a 0) d) r),rfl⟩

theorem rCall_ok (r : ℕ) :
    View.Uses h (master h)
      (stage h (ColumnRetry.allocation p r) (retryRun h d.rot.profile (generated J.profile d.f d.z) a r))
      (rCall h a z (Param.bits Header.wire d) r) := by
  apply via
  unfold rCall
  cases r with
  | zero =>
    rw [ite_eq_left rfl]
    dsimp only [zeroCall]
    rw [once_stream]
    exact ⟨_,(key_ok h (J := J) (m := ColumnRetry.allocation p 0)
      (u := retryFee p J.data.precision a 0)
      (ρ := fun d => retryRun h d.rot.profile (generated J.profile d.f d.z) a 0) (retried h z a 0) d),rfl⟩
  | succ r =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    dsimp only [pCall,Nat.succ_sub_one]
    rw [Batch.Macro.unfold_eq,Batch.Rows.placements,Batch.Rows.total]
    have b := row_step (J := d.rot.pack) h a (d.rot.ok d.z)
      (k := applyKey h (Batch.Rows.size p) (key h (J := J) (m := ColumnRetry.allocation p 1)
      (u := retryFee p J.data.precision a 1)
      (ρ := fun d => retryRun h d.rot.profile (generated J.profile d.f d.z) a 1) (retried h z a 1)) d) ((probes h a z).ok d)
    rw [Rotation.gen d.rot d.z,Rotation.compat] at b
    exact ⟨_,(b (key_ok h (J := J) (m := ColumnRetry.allocation p 1)
      (u := retryFee p J.data.precision a 1)
      (ρ := fun d => retryRun h d.rot.profile (generated J.profile d.f d.z) a 1) (retried h z a 1) d) r),rfl⟩

end EndKey
end ExpLUTSaved.Uniform.Depth
