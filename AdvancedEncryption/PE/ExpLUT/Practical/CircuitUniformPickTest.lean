import PE.ExpLUT.Practical.CircuitUniformSelectable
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

namespace Adjustable
open Depth
open Depth.EndKey (Run input projection anchors attempts anchorsR retryR classic run retryRun work anchorsFee attemptFee)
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

open Batch.Indexed (size front size_eq candidate flags)
open Param (FrameP)
open Batch (Test Tests schedule schedule_run)

def pickTest (J : InputData p) (k n : ℕ) :
    Param.Network (Request.wire (J := J) (k := k)) (size p) n
      (initFee k + Extension.slots p * slotCost p k) (fun d => flags p d.spec.a) := by
  obtain ⟨D₀,q,w⟩ := prepare (Request.raw J k (size p) n)
  let F (i : Fin (Extension.slots p)) (t : FrameP (Request J k) (size p) n) :=
    (candidate p t.1.spec.a (Extension.slice t.2.1.val (Batch.Indexed.offset i) Extension.width)).isSome
  have step (i : Fin (Extension.slots p)) (H : Ctx (FrameP (Request J k) (size p) n))
      (e : D₀ ≼ₛ H) :
      Σ D, Plan H D (slotCost p k) ×' Known D (F i) := by
    have l : Batch.Indexed.offset i + Extension.width ≤ size p := by rw [size_eq]; exact (Batch.Indexed.bound i).trans (Nat.le_add_right _ _)
    obtain ⟨D,o,b,_⟩ := slot h (w.inc e)
      (KeyNet.Indexed.sliced ((Param.coins Request.wire).trans (q.sub.trans e)) (Batch.Indexed.offset i) l)
    exact ⟨D,o,b⟩
  obtain ⟨D,o,b⟩ := many (fun i H => Known H (F i)) (fun _ _ _ e x => x.inc e) step
  refine ⟨D,q.seq o,fun i => ?_⟩
  by_cases l : i.val < front p
  · have v := (Nat.div_lt_iff_lt_mul (by decide : 0 < Extension.width)).mpr l
    simp only [flags,ite_eq_left l]
    exact b ⟨_,v⟩
  · simp only [flags,ite_eq_right l]
    exact kc false

variable (a : Extension.Profile)

theorem index_step {k : Kernel} {t : Test (Batch.Indexed.size p) (input h).bits}
    (g : Tests t (Batch.Indexed.flags p a)) (e : Correct k
    (EndKey.stage h (Extension.allocated p 0) (run h J.profile (generated J.profile f z) a 0))) (r : ℕ) :
    Correct (schedule (Extension.allocated p r) r t
      k (Batch.Indexed.loc p))
      (EndKey.stage h (Extension.allocated p r) (run h J.profile (generated J.profile f z) a r)) := by
  constructor
  intro x w s hw i
  obtain ⟨_,l,b⟩ := schedule_run _ r t k
    (Batch.Indexed.loc p) g i (Batch.Indexed.loc_lt r)
  refine b.trans ((e.run _ _ _ List.length_ofFn l).trans ?_)
  let F := fun y : Option (Fin (Extension.slots p) → ZMod p.q) × List Bool =>
    (keyCode h).put (((input h).get x).bind fun v =>
      y.1.bind fun d => EndKey.finish h J.profile (generated J.profile f z) (projection v.2)
        v.1.1 v.1.2 d y.2)
  exact congrArg F (Batch.Indexed.selected (p := p) a r x w)

end Adjustable
end ExpLUTSaved.Uniform
