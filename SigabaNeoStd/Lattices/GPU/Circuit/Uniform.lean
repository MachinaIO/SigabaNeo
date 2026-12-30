import SigabaNeoStd.Lattices.GPU.Circuit.Reply
import SigabaNeoStd.Lattices.GPU.Circuit.Draw
import SigabaNeoStd.Lattices.GPU.Circuit.Trials
import SigabaNeoStd.Lattices.GPU.TapeWords
import SigabaNeoStd.Lattices.GPU.Run.UniformRun

/-! # Bounded uniform sampling

The high output bit records whether any coefficient exhausted its budget.
All returned words, including the successful ones on a failed launch, are observable.
-/
namespace SigabaNeo.Lattices.GPU.Rns
open Fixed Hardware PtxSym
open Fixed.Unsigned (Word Flag U64 Context)

def sampleOutput (p : RnsUniformParam) (b : ByteArray) : Env [.uint (sampleWidth p.N)] :=
  let f := fun i => (uniformCoeffRaw p.q (UInt64.ofNat (uniformLimit p.w p.q)) b
    (i*p.trials) p.trials).2
  sampleValue p.N (uniformAbortedPrefix p b p.N) f

theorem encodeSample_output (p : RnsUniformParam) (b : ByteArray) :
    encodeSample p.N (sampleOutput p b) = Reply.single (rawUniformStatus p b) (rawUniformOut p b) := by
  unfold sampleOutput
  dsimp only
  rw [encodeSample_value]
  unfold rawUniformStatus
  cases uniformAbortedPrefix p b p.N <;> rfl

def trialBytes (p : RnsUniformParam) : ℕ := 8*(p.N*p.trials)

private theorem positive (p : RnsUniformParam) (h : rnsUniformSampleFits p) : 0 < trialBytes p :=
  Nat.mul_pos (by decide) (Nat.mul_pos h.1 h.2.2.2.2.2.2.1)

def trialNet (p : RnsUniformParam) {C : Context} (u : Word C (8*trialBytes p)) :
    Word C (1 + 64*p.N) :=
  let f := trials p u.atWord
  let status := Word.choose (aborted f p.N) (.constant 1 1) (.constant 1 0)
  status.cat (Word.collect (fun i => (f i).data) p.N)

theorem trialNet_eval (p : RnsUniformParam) {C : Context} (u : Word C (8*trialBytes p))
    (x : C.Input) :
    sampleOutput p (tapeBytes (u.bits x).toFin) = .cons ⟨(trialNet p u).bits x⟩ .nil := by
  let b := tapeBytes (u.bits x).toFin
  have hu (i : ℕ) : (u.atWord i).value x = wordAt b i :=
    (Word.value_atWord u i x).trans (wordAt_tape (n := p.N*p.trials) (u.bits x) i).symm
  let f := trials p u.atWord
  let w := fun i => (uniformCoeffRaw p.q (UInt64.ofNat (uniformLimit p.w p.q)) b
    (i*p.trials) p.trials).2
  have hw : packWords p.N w = (Word.collect (fun i => (f i).data) p.N).bits x := by
    apply packWords_eq_collect
    intro i _
    exact congrArg Prod.snd (scan_eval _ _ u.atWord x b hu (i*p.trials) p.trials).symm
  have hs : BitVec.ofBool (uniformAbortedPrefix p b p.N) =
      (Word.choose (aborted f p.N) (.constant 1 1) (.constant 1 0)).bits x := by
    rw [Word.bits_choose, Word.bits_constant, Word.bits_constant]
    rw [show (aborted f p.N).test x = _ from aborted_test p _ _ b hu p.N]
    cases uniformAbortedPrefix p b p.N <;> rfl
  have he : BitVec.ofBool (uniformAbortedPrefix p b p.N) ++ packWords p.N w =
      (trialNet p u).bits x := by
    rw [hs, hw, trialNet, Word.bits_cat]
  exact congrArg (fun z => Bundle.cons (Val.mk (t := .uint (sampleWidth p.N)) z) .nil) he

def uniformSample (p : RnsUniformParam) (h : rnsUniformSampleFits p) :=
  draw ⟨"RnsUniformSample", by decide⟩ (positive p h) (sampleWidth p.N) (trialNet p)

def uniformSampleGPU (p : RnsUniformParam) :=
  let m := modNormParams p.q
  sampler (sampleWidth p.N) rnsUniformSampleArt
    [UInt64.ofNat p.N, UInt64.ofNat p.q, UInt64.ofNat p.trials,
      UInt64.ofNat (uniformLimit p.w p.q), m.pow2s, m.s, m.d, m.v] (8*p.N) (trialBytes p)
    (sampleOutput p) (encodeSample p.N) (encodeSample_injective p.N)

theorem uniformSample_correct (p : RnsUniformParam) (h : rnsUniformSampleFits p) :
    (uniformSampleGPU p).Correct (uniformSample p h) := by
  unfold uniformSampleGPU uniformSample
  dsimp only
  refine sampler_correct rnsUniformSample_ptx_decoded ?_ ?_ (trialNet_eval p)
  · have hn := h.2.1
    have ht := Nat.mul_le_mul hn h.2.2.2.2.2.2.2
    simp [trialBytes]
    omega
  · intro b hb
    rw [encodeSample_output]
    exact rnsUniformSample_ptx_terminates p h b hb

theorem uniformSample_distribution (p : RnsUniformParam) (h : rnsUniformSampleFits p) (x : Env []) :
    (uniformCoinBytes (trialBytes p)).map ((uniformSampleGPU p).run x) =
      (uniformSample p h).circuit.law x :=
  (uniformSample_correct p h).distribution x

theorem uniformSample_readback (p : RnsUniformParam) (h : rnsUniformSampleFits p) (x : Env []) :
    (uniformCoinBytes (trialBytes p)).map (fun b => Reply.single (rawUniformStatus p b) (rawUniformOut p b)) =
      ((uniformSample p h).circuit.law x).map (encodeSample p.N) := by
  have he := (uniformSample_correct p h).readbackLaw x
  change (uniformCoinBytes (trialBytes p)).map (fun b => encodeSample p.N (sampleOutput p b)) =
    ((uniformSample p h).circuit.law x).map (encodeSample p.N) at he
  simpa only [encodeSample_output] using he

end SigabaNeo.Lattices.GPU.Rns
