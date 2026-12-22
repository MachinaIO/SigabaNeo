import PE.ExpLUT.Practical.CircuitUniformProjectedRows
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

open Batch (Test)
theorem index_step {k : Kernel} (e : Correct k
    (stage h (Extension.allocated p 0) (run h J.profile (generated J.profile f z) a 0))) (r : ℕ) :
    Correct (schedule (Extension.allocated p r) r (Batch.Indexed.probes h a (input h).bits).test
      k (Batch.Indexed.loc p))
      (stage h (Extension.allocated p r) (run h J.profile (generated J.profile f z) a r)) := by
  constructor
  intro x w s hw i
  obtain ⟨_,l,b⟩ := schedule_run _ r (Batch.Indexed.probes h a (input h).bits).test k
    (Batch.Indexed.loc p) (Batch.Network.tests _) i (Batch.Indexed.loc_lt r)
  refine b.trans ((e.run _ _ _ List.length_ofFn l).trans ?_)
  let F := fun y : Option (Fin (Extension.slots p) → ZMod p.q) × List Bool =>
    (keyCode h).put (((input h).get x).bind fun v =>
      y.1.bind fun d => EndKey.finish h J.profile (generated J.profile f z) (projection v.2)
        v.1.1 v.1.2 d y.2)
  exact congrArg F (Batch.Indexed.selected (p := p) a r x w)

theorem row_step {k : Kernel} {t : Test (Batch.Rows.size p) (input h).bits}
    (v : Tests t (flags h a z))
    (e : Correct k (stage h (ColumnRetry.allocation p 1) (retryRun h J.profile (generated J.profile f z) a 1))) (r : ℕ) :
    Correct (schedule (ColumnRetry.allocation p (r+1)) r t k (Batch.Rows.loc p r))
      (stage h (ColumnRetry.allocation p (r+1)) (retryRun h J.profile (generated J.profile f z) a (r+1))) := by
  constructor
  intro x w s hw i
  obtain ⟨_,l,b⟩ := schedule_run _ r t k (Batch.Rows.loc p r) v i (Batch.Rows.loc_lt r)
  refine b.trans ((e.run _ _ _ List.length_ofFn l).trans ?_)
  exact (eval_eq h a z 1 x _).trans
    ((result_eq h a z r x w).trans (eval_eq h a z (r+1) x w).symm)

end EndKey
end ExpLUTSaved.Uniform.Depth
