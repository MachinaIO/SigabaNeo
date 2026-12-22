import PE.ExpLUT.Practical.CircuitUniformIndexed
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open Cslib.Probability FinitePE BlockSampler PreimageSampling
open ExpLUTSaved.EncNet (Frame)
open ExpLUTSaved.KeyNet (input work)
set_option maxHeartbeats 450000
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
namespace Indexed
variable {p : Params}
variable (h : FinitePE.Fits p) (a : Extension.Profile)
include h
def probes (n : ℕ) : Network (size p) n
    (Extension.slots p * KeyNet.Indexed.slotCost p (KeyNet.Indexed.span a)) (flags p a) := by
  let F (i : Fin (Extension.slots p)) (t : Frame (size p) n) :=
    (candidate p a (Extension.slice t.1.val (offset i) Extension.width)).isSome
  have step (i : Fin (Extension.slots p)) (H : Ctx (Frame (size p) n))
      (e : EncNet.initial (size p) n ≼ₛ H) :
      Σ D, Plan H D (KeyNet.Indexed.slotCost p (KeyNet.Indexed.span a)) ×' Known D (F i) := by
    have l : offset i + Extension.width ≤ size p := by rw [size_eq]; exact (bound i).trans (Nat.le_add_right _ _)
    obtain ⟨D,o,b,_⟩ := KeyNet.Indexed.slot h a
      (KeyNet.Indexed.sliced (KeyNet.tapeBits e) (offset i) l)
    exact ⟨D,o,b⟩
  obtain ⟨D,o,b⟩ := many (fun i H => Known H (F i)) (fun _ _ _ e x => x.inc e) step
  refine ⟨D,o,fun i => ?_⟩
  by_cases l : i.val < front p
  · have v := (Nat.div_lt_iff_lt_mul (by decide : 0 < Extension.width)).mpr l
    simp only [flags,ite_eq_left l]
    exact b ⟨_,v⟩
  · simp only [flags,ite_eq_right l]
    exact kc false

variable {J : KeyNet.InputData p} {f : BlockSampler.Factors}
  (z : Initialized J.profile f)
include z

def tail : Kernel :=
  let v := KeyNet.widths h z
  Kernel.of (KeyNet.Indexed.indexedFile h v.1 v.2 z a 0)

theorem tail_correct : Correct (tail h a z)
    (Extension.indexedCore h J.profile (generated J.profile f z) a 0).keyGen := by
  let v := KeyNet.widths h z
  exact end_correct (S := (Extension.indexedCore h J.profile (generated J.profile f z) a 0).keyGen)
    (KeyNet.build h (KeyNet.Indexed.indexedBody h v.1 v.2 z a 0)) (fun _ => rfl)

def kernel (r : ℕ) :=
  schedule (Extension.allocated p r) r (probes h a (input h).bits).test (tail h a z) (loc p)

theorem correct (r : ℕ) : Correct (kernel h a z r)
    (Extension.indexedCore h J.profile (generated J.profile f z) a r).keyGen := by
  constructor
  intro x w s hw e
  obtain ⟨t,l,b⟩ := schedule_run _ r (probes h a (input h).bits).test (tail h a z) (loc p)
    (Network.tests _) e (loc_lt r)
  refine b.trans (((tail_correct h a z).run _ _ _ List.length_ofFn l).trans ?_)
  let F := fun y : Option (Fin (Extension.slots p) → ZMod p.q) × List Bool =>
    (keyCode h).put (((input h).get x).bind fun v =>
      y.1.bind fun d => Extension.finish h J.profile (generated J.profile f z) v.2
        v.1.1 v.1.2 d y.2)
  exact congrArg F (selected (p := p) a r x w)

end Indexed
end ExpLUTSaved.Uniform.Batch
