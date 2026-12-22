import PE.ExpLUT.Practical.CircuitUniformFactorTest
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

open Param (Rotation Spectrum rootW init pins parse coins bits body body_correct install FrameP Pins)

open Param (index_step row_step setTest)
open FinitePE Batch BlockSampler
open ExpLUTSaved.KeyNet (input)
open Batch.Macro (book gen)
variable {f : BlockSampler.Factors} (h : FinitePE.Fits p) (a : Extension.Profile)
  (z : Initialized J.profile f)

def static (bs : List Bool) : Call :=
  (once (keyBits p) (input h).bits
    (install (keyBits p) (input h).bits bs (key h (J := J) (m := keyBits p)
      (u := bodyFee p J.data.precision)
      (ρ := fun d => ExpLUTSaved.KeyNet.classicalRun h (d.rot.valid d.z) d.g) (classical h z))),0)

def iCall (bs : List Bool) (r : ℕ) : Call :=
  (book (Batch.Indexed.size p) (Batch.Indexed.front p)
    (Batch.Indexed.probes h a (input h).bits).test
    (install (Batch.Indexed.size p) (input h).bits bs (key h (J := J) (m := Extension.allocated p 0)
      (u := KeyNet.Indexed.work p J.data.precision a 0)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.run h (d.rot.valid d.z) a 0) (indexed h z a 0)))
    (Batch.Indexed.coeffs p),r)

def zeroCall (bs : List Bool) : Call :=
  (once (ColumnRetry.allocation p 0) (input h).bits
    (install (ColumnRetry.allocation p 0) (input h).bits bs (key h (J := J) (m := ColumnRetry.allocation p 0)
      (u := KeyNet.Indexed.retryWork p J.data.precision a 0)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.retryRun h (d.rot.valid d.z) a 0) (retried h z a 0))),0)

def pCall (bs : List Bool) (r : ℕ) : Call :=
  (book (Rows.size p) (Rows.gap p) (setTest bs (probes h a z).test)
    (install (Rows.size p) (input h).bits bs (key h (J := J) (m := ColumnRetry.allocation p 1)
      (u := KeyNet.Indexed.retryWork p J.data.precision a 1)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.retryRun h (d.rot.valid d.z) a 1) (retried h z a 1))) (Rows.coeffs p),r)

def rCall (bs : List Bool) (r : ℕ) : Call :=
  if r = 0 then zeroCall h a z bs else pCall h a z bs (r-1)

variable (d : Header J)
theorem static_ok :
    Computes (static h z (bits Header.wire d))
      (FinitePE.core h d.rot.profile d.g (generated J.profile d.f d.z)).keyGen := by
  unfold Computes codeword static
  dsimp only
  rw [once_compiled]
  exact (key_ok h (J := J) (m := keyBits p)
      (u := bodyFee p J.data.precision)
      (ρ := fun d => ExpLUTSaved.KeyNet.classicalRun h (d.rot.valid d.z) d.g) (classical h z) d).packet

theorem iCall_ok (r : ℕ) :
    Computes (iCall h a z (bits Header.wire d) r)
      (Extension.indexedCore h d.rot.profile (generated J.profile d.f d.z) a r).keyGen := by
  unfold Computes codeword iCall
  dsimp only
  rw [Macro.gen_eq,Batch.Indexed.placements,Batch.Indexed.total]
  have b := index_step (J := d.rot.pack) h a (d.rot.ok d.z)
    (k := applyKey h (Batch.Indexed.size p) (key h (J := J) (m := Extension.allocated p 0)
      (u := KeyNet.Indexed.work p J.data.precision a 0)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.run h (d.rot.valid d.z) a 0) (indexed h z a 0)) d)
  rw [Rotation.gen,Rotation.compat] at b
  exact (b (key_ok h (J := J) (m := Extension.allocated p 0)
      (u := KeyNet.Indexed.work p J.data.precision a 0)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.run h (d.rot.valid d.z) a 0) (indexed h z a 0) d) r).packet

theorem rCall_ok (r : ℕ) :
    Computes (rCall h a z (bits Header.wire d) r)
      (ColumnRetry.core h d.rot.profile (generated J.profile d.f d.z) r a).keyGen := by
  unfold Computes codeword rCall
  cases r with
  | zero =>
    rw [ite_eq_left rfl]
    dsimp only [zeroCall]
    rw [once_compiled]
    exact (key_ok h (J := J) (m := ColumnRetry.allocation p 0)
      (u := KeyNet.Indexed.retryWork p J.data.precision a 0)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.retryRun h (d.rot.valid d.z) a 0) (retried h z a 0) d).packet
  | succ r =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    dsimp only [pCall,Nat.succ_sub_one]
    rw [Macro.gen_eq,Rows.placements,Rows.total]
    have b := row_step (J := d.rot.pack) h a (d.rot.ok d.z)
      (k := applyKey h (Rows.size p) (key h (J := J) (m := ColumnRetry.allocation p 1)
      (u := KeyNet.Indexed.retryWork p J.data.precision a 1)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.retryRun h (d.rot.valid d.z) a 1) (retried h z a 1)) d) ((probes h a z).ok d)
    rw [Rotation.gen,Rotation.compat] at b
    exact (b (key_ok h (J := J) (m := ColumnRetry.allocation p 1)
      (u := KeyNet.Indexed.retryWork p J.data.precision a 1)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.retryRun h (d.rot.valid d.z) a 1) (retried h z a 1) d) r).packet

end ExpLUTSaved.Uniform.Variable
