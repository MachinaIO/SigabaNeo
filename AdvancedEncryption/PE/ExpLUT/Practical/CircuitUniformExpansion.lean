import PE.ExpLUT.Practical.CircuitUniformRowTest

/-! Assemble the root-parametric key bodies. The retry expansion does not
need another copy of the root data on its input. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Param
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet
open FixedPoint SpectralSampler PreimageSampling
open ExpLUTSaved.KeyNet (Static Limits WideEnough raw raw_decode height assembled)
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
variable {p : Params} {J : InputData p}
variable {S : Type} {G H : Ctx S} {k m n u v : ℕ}

open FinitePE Batch BlockSampler
open ExpLUTSaved.KeyNet (input)
open Batch.Macro (book gen)
variable {f : BlockSampler.Factors} (h : FinitePE.Fits p) (a : Extension.Profile)
  (z : Initialized J.profile f)

theorem index_step {k : Kernel} (e : Correct k
    (Extension.indexedCore h J.profile (generated J.profile f z) a 0).keyGen) (r : ℕ) :
    Correct (schedule (Extension.allocated p r) r (Batch.Indexed.probes h a (input h).bits).test
      k (Batch.Indexed.loc p))
      (Extension.indexedCore h J.profile (generated J.profile f z) a r).keyGen := by
  constructor
  intro x w s hw i
  obtain ⟨_,l,b⟩ := schedule_run _ r (Batch.Indexed.probes h a (input h).bits).test k
    (Batch.Indexed.loc p) (Batch.Network.tests _) i (Batch.Indexed.loc_lt r)
  refine b.trans ((e.run _ _ _ List.length_ofFn l).trans ?_)
  let F := fun y : Option (Fin (Extension.slots p) → ZMod p.q) × List Bool =>
    (keyCode h).put (((input h).get x).bind fun v =>
      y.1.bind fun d => Extension.finish h J.profile (generated J.profile f z) v.2
        v.1.1 v.1.2 d y.2)
  exact congrArg F (Batch.Indexed.selected (p := p) a r x w)

theorem row_step {k : Kernel} {t : Test (Rows.size p) (input h).bits}
    (v : Tests t (Rows.flags h a z))
    (e : Correct k (ColumnRetry.core h J.profile (generated J.profile f z) 1 a).keyGen) (r : ℕ) :
    Correct (schedule (ColumnRetry.allocation p (r+1)) r t k (Rows.loc p r))
      (ColumnRetry.core h J.profile (generated J.profile f z) (r+1) a).keyGen := by
  constructor
  intro x w s hw i
  obtain ⟨_,l,b⟩ := schedule_run _ r t k (Rows.loc p r) v i (Rows.loc_lt r)
  refine b.trans ((e.run _ _ _ List.length_ofFn l).trans ?_)
  exact (Rows.eval_eq h a z 1 x _).trans
    ((Rows.result_eq h a z r x w).trans (Rows.eval_eq h a z (r+1) x w).symm)

def static (g : BlockSampler.Factors) (bs : List Bool) : Call :=
  (once (keyBits p) (input h).bits
    (install (keyBits p) (input h).bits bs (key h (J := J) (m := keyBits p)
      (u := bodyCost p J.data.precision g)
      (ρ := fun d => ExpLUTSaved.KeyNet.classicalRun h (d.valid z) g) (classical h z g))),0)

def iCall (bs : List Bool) (r : ℕ) : Call :=
  (book (Batch.Indexed.size p) (Batch.Indexed.front p)
    (Batch.Indexed.probes h a (input h).bits).test
    (install (Batch.Indexed.size p) (input h).bits bs (key h (J := J) (m := Extension.allocated p 0)
      (u := KeyNet.Indexed.work p J.data.precision a 0)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.run h (d.valid z) a 0) (indexed h z a 0)))
    (Batch.Indexed.coeffs p),r)

def zeroCall (bs : List Bool) : Call :=
  (once (ColumnRetry.allocation p 0) (input h).bits
    (install (ColumnRetry.allocation p 0) (input h).bits bs (key h (J := J) (m := ColumnRetry.allocation p 0)
      (u := KeyNet.Indexed.retryWork p J.data.precision a 0)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.retryRun h (d.valid z) a 0) (retried h z a 0))),0)

def pCall (bs : List Bool) (r : ℕ) : Call :=
  (book (Rows.size p) (Rows.gap p) (setTest bs (probes h a z).test)
    (install (Rows.size p) (input h).bits bs (key h (J := J) (m := ColumnRetry.allocation p 1)
      (u := KeyNet.Indexed.retryWork p J.data.precision a 1)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.retryRun h (d.valid z) a 1) (retried h z a 1))) (Rows.coeffs p),r)

def rCall (bs : List Bool) (r : ℕ) : Call :=
  if r = 0 then zeroCall h a z bs else pCall h a z bs (r-1)

variable (d : Rotation J)
theorem static_ok (g : BlockSampler.Factors) :
    Computes (static h z g (bits Rotation.wire d))
      (FinitePE.core h d.profile g (generated J.profile f z)).keyGen := by
  unfold Computes codeword static
  dsimp only
  rw [once_compiled]
  exact (key_ok h (J := J) (m := keyBits p)
      (u := bodyCost p J.data.precision g)
      (ρ := fun d => ExpLUTSaved.KeyNet.classicalRun h (d.valid z) g) (classical h z g) d).packet

theorem iCall_ok (r : ℕ) :
    Computes (iCall h a z (bits Rotation.wire d) r)
      (Extension.indexedCore h d.profile (generated J.profile f z) a r).keyGen := by
  unfold Computes codeword iCall
  dsimp only
  rw [Macro.gen_eq,Batch.Indexed.placements,Batch.Indexed.total]
  have b := index_step (J := d.pack) h a (d.ok z)
    (k := applyKey h (Batch.Indexed.size p) (key h (J := J) (m := Extension.allocated p 0)
      (u := KeyNet.Indexed.work p J.data.precision a 0)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.run h (d.valid z) a 0) (indexed h z a 0)) d)
  rw [Rotation.gen,Rotation.compat] at b
  exact (b (key_ok h (J := J) (m := Extension.allocated p 0)
      (u := KeyNet.Indexed.work p J.data.precision a 0)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.run h (d.valid z) a 0) (indexed h z a 0) d) r).packet

theorem rCall_ok (r : ℕ) :
    Computes (rCall h a z (bits Rotation.wire d) r)
      (ColumnRetry.core h d.profile (generated J.profile f z) r a).keyGen := by
  unfold Computes codeword rCall
  cases r with
  | zero =>
    rw [ite_eq_left rfl]
    dsimp only [zeroCall]
    rw [once_compiled]
    exact (key_ok h (J := J) (m := ColumnRetry.allocation p 0)
      (u := KeyNet.Indexed.retryWork p J.data.precision a 0)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.retryRun h (d.valid z) a 0) (retried h z a 0) d).packet
  | succ r =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    dsimp only [pCall,Nat.succ_sub_one]
    rw [Macro.gen_eq,Rows.placements,Rows.total]
    have b := row_step (J := d.pack) h a (d.ok z)
      (k := applyKey h (Rows.size p) (key h (J := J) (m := ColumnRetry.allocation p 1)
      (u := KeyNet.Indexed.retryWork p J.data.precision a 1)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.retryRun h (d.valid z) a 1) (retried h z a 1)) d) ((probes h a z).ok d)
    rw [Rotation.gen,Rotation.compat] at b
    exact (b (key_ok h (J := J) (m := ColumnRetry.allocation p 1)
      (u := KeyNet.Indexed.retryWork p J.data.precision a 1)
      (ρ := fun d => ExpLUTSaved.KeyNet.Indexed.retryRun h (d.valid z) a 1) (retried h z a 1) d) r).packet

end ExpLUTSaved.Uniform.Param
