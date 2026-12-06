import PE.Impl.ExpLUT.Asymptotic.KeyEvalCost
import PE.Impl.ExpLUT.Prog.KeyTimeFront

/-! The input parser, public evaluator, and tape bounds at the proposal boundary. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.KeyEval
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime

def inputClock (M : ℕ) :=
  (2*(M+1)+3) + (4*(2*M+5)+ ((42*(0+M)+50)*(2*M+5)+(42*(M+M)+50)*(2*M+5)))

theorem input_cert (D : Dims) (M : ℕ) (hM : 1 ≤ M)
    (hp : codecSize (mpkEnc D) ≤ M) (ht : codecSize (matE D (Wb D) (Fin D.K)) ≤ M) (a : Fin 105 → ℕ) (ha : ∀ t, a t ≤ M) :
    Cert (MVM.compile (keyInputC D)) a (keyInputResult D M a) (inputClock M) := by
  let ai := initBitsResult a
  let ap := fieldResult 0 17 (codecSize (mpkEnc D)) M ai
  have hi := initBits_top M hM a ha
  have hbit := (initBits_sources a).2
  have hpt := fieldResult_top 0 17 _ M ai hi hp
  have hpb : ap (tR rB1) = 1 :=
    (fieldResult_other 0 17 rB1 (codecSize (mpkEnc D)) M ai
      (by decide) (by decide) (by decide)).trans hbit
  have p0 := compile_clr_cert 6 a M ha
  have p1 := compile_bitsC 5 rB1 6 (by decide) (by decide) (by decide) M
    hM (Function.update a (tR 6) 0)
    (update_top a M ha (tR 6) 0 (Nat.zero_le _))
  have p2 := compile_readFieldC 0 17 (by decide) (by decide) 0 (codecSize (mpkEnc D))
    M ai hi hbit (by omega) hp
  have p3 := compile_readFieldC 0 16 (by decide) (by decide) (codecSize (mpkEnc D))
    (codecSize (matE D (Wb D) (Fin D.K))) M ap hpt hpb hp ht
  rw [keyInputC]
  apply (p0.seq (p1.seq (p2.seq p3))).mono le_rfl le_rfl
  calc
    _ ≤ (2 * (M + 1) + 3) +
        (4 * (2 * M + 5) +
          ((42 * (0 + M) + 50) * (2 * M + 5) +
            (42 * (M + M) + 50) * (2 * M + 5))) := by gcongr
    _ ≤ inputClock M := le_rfl

theorem scratch_le (D : Dims) (M : ℕ) (hb : D.b = 22) (a : Fin 105 → ℕ)
    (ht : ∀ t, a t ≤ M) (hl : EvalLengths D a) :
    scratchCaps (fun r ↦ a (tR r)) ≤ (envelope M D.N D.K) := by
  intro r
  fin_cases r <;> simp [scratchCaps, envelope]
  all_goals first
    | exact ht _
    | exact hl.tk1.le.trans (Nat.sub_le _ _)
    | simpa [hb] using hl.tk.le
    | simpa [hb] using hl.z.le
    | simpa [hb] using hl.one.le
    | simpa [hb] using hl.t4k.le
    | simpa [hb] using hl.t2k.le
    | simpa [hb] using hl.tw.le
    | simpa [hb] using hl.tb.le
    | simpa [hb] using hl.te.le
    | simpa [hb] using hl.t15.le
    | simpa [hb] using hl.bit1.le
    | simpa [hb] using hl.tknk.le

/-- The clear routine accepts arbitrary old scratch lengths bounded by M. -/
theorem scratch_cert (D : Dims) (M : ℕ) (hb : D.b = 22) (a : Fin 105 → ℕ)
    (h : RingInputs M D.N D.K a) (hl : EvalLengths D a) :
    Cert (MVM.compile evalScratchC) a
      (layout M D.N D.K (envelope M D.N D.K)) (13*(2*M+5)) := by
  let b := fun r ↦ a (tR r)
  have hi : RingInputs M D.N D.K
      (layout M D.N D.K b) :=
    layout_inputs _ _ _ b (fun r ↦ h.top (tR r)) h.ring h.dimension h.width
  have hin := le_layout M D.N D.K b a h.top
    h.templateK h.templateN h.zeros.le h.ones (fun _ ↦ le_rfl)
  exact (compile_evalScratchC _ _ _ b hi).mono hin
    (layout_mono _ _ _ (scratch_le D M hb a h.top hl)) le_rfl


def readyClock (M N K : ℕ) := (5+(32*M+1))*(2*M+5)+4*((42*M+50)*(2*M+5))+
  13*(2*M+5)+clock M N K

theorem ready_cert (D : Dims) (M : ℕ) (hb : D.b = 22) (hc : Capacity M D.N D.K)
    (hw : ((evalInitOps D).map (fun op ↦ op.2.weightBound)).sum ≤ M)
    (hp : codecSize (mpkEnc D) ≤ M) (a : Fin 105 → ℕ) (h : RingInputs M D.N D.K a) :
    Cert (MVM.compile (evalReadyC D)) a (layout M D.N D.K (envelope M D.N D.K))
      (readyClock M D.N D.K) := by
  have hM : 1 ≤ M := by have := hc.table; omega
  let ai := templateBounds M (evalInitOps D) (initBitsResult a)
  let af := evalFieldsResult D M ai
  obtain ⟨p0,hi⟩ := compile_evalInitC_ringInputs D M D.N D.K hM a h hw
  have hbit := evalInitBounds_bit D M a
  have hl := (evalInitBounds_lengths D M a).evalFields M
  have hf := hi.evalFields D hp
  have p1 := compile_evalFieldsC D M ai hi.top hbit hp
  have p2 := scratch_cert D M hb af hf hl
  have p3 := compile_evalC_family M D.N D.K _ (envelope_inputs hc) (envelope_caps hc) hc.table hc.matrix
  rw [evalReadyC, evalPublicC]
  apply (p0.seq (p1.seq (p2.seq p3))).mono le_rfl le_rfl
  have hw' := (templateTimeWeight_le (evalInitOps D)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 32 hw) 1)
  unfold readyClock
  rw [show ∀ a b c d : ℕ, a+b+c+d = a+(b+(c+d)) by intros; omega]
  gcongr

def prepareClock (M N K : ℕ) := inputClock M + (readyClock M N K + (2*M+5) + (2*M+5))

theorem prepare_cert (D : Dims) (M : ℕ) (hb : D.b = 22) (hc : Capacity M D.N D.K)
    (hw : ((evalInitOps D).map (fun op ↦ op.2.weightBound)).sum ≤ M)
    (hp : codecSize (mpkEnc D) ≤ M) (ht : codecSize (matE D (Wb D) (Fin D.K)) ≤ M)
    (a : Fin 105 → ℕ) (h : RingInputs M D.N D.K a) :
    Cert (MVM.compile (keyPrepareC D)) a (layout M D.N D.K (fun _ => M))
      (prepareClock M D.N D.K) := by
  have hM : 1 ≤ M := by have := hc.table; omega
  have pi := input_cert D M hM hp ht a h.top
  have hi := keyInputResult_inputs D M D.N D.K a h hM hp ht
  have p0 := (ready_cert D M hb hc hw hp _ hi).mono le_rfl
    (layout_mono _ _ _ (envelope_top hc)) le_rfl
  have hg := layout_inputs M D.N D.K (fun _ => M) (fun _ => le_rfl) hc.ring hc.degree hc.width
  have p1 := layout_copy M D.N D.K (fun _ => M) hg.top 8 rA le_rfl
  have p2 := layout_copy M D.N D.K (fun _ => M) hg.top 14 17 le_rfl
  rw [keyPrepareC, keyEvalPrepareC]
  exact (pi.seq (p0.seq (p1.seq p2))).mono le_rfl le_rfl (by unfold prepareClock; omega)

end AdvancedEncryption.ExpLUT.Asymptotic.KeyEval
