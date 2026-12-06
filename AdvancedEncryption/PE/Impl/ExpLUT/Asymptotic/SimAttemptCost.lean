import PE.Impl.ExpLUT.Asymptotic.KeyProposalCost
import PE.Impl.ExpLUT.Asymptotic.SimUCost
import PE.Impl.ExpLUT.Prog.RedKeyTMv

/-! Register and clock certificates for the simulated trapdoor key. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.SimCandidate
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime
open RedKeyT (mvSubT rktMvSubC top_of_inputs)

def corrClock (D : Dims) (M I : ℕ) := (32*I+4)*(2*M+5) + ((32*I+4)*(2*M+5) + mvSubT M D.N D.K I I)

theorem corr {D : Dims} {M I : ℕ} (ctx : Candidate.Room D M I) (v17 : ℕ)
    (hi : RingInputs M D.N D.K (layout M D.N D.K (stdX D M M v17 M M))) (z p : ℕ) (hz : z ≤ I) (hp : p ≤ I) :
    let b := stdX D M M v17 M M
    let c := Function.update (Function.update (Function.update b rVm z) rVn p) 18 (I*(D.N*D.K))
    Cert (MVM.compile (.seq (natC rVm rB1 z) (.seq (natC rVn rB1 p) mvSubC)))
      (layout M D.N D.K b) (layout M D.N D.K c) (corrClock D M I) ∧ RingInputs M D.N D.K (layout M D.N D.K c) := by
  let b := stdX D M M v17 M M
  have p1 := layout_nat_update M D.N D.K b hi rVm rB1 (by decide) z (by rfl) (hz.trans ctx.indices)
  let b1 := Function.update b rVm z
  have h1 := hi.update_layout rVm z (hz.trans ctx.indices)
  have p2 := layout_nat_update M D.N D.K b1 h1 rVn rB1 (by decide) p (by rfl) (hp.trans ctx.indices)
  let b2 := Function.update b1 rVn p
  have h2 := h1.update_layout rVn p (hp.trans ctx.indices)
  have p3 := rktMvSubC M D.N D.K I I b2 h2 rfl hi.ring hi.ring hi.ring le_rfl
    (show z ≤ M from hz.trans ctx.indices) hz le_rfl hp ctx.offsets
  refine ⟨(p1.seq (p2.seq p3)).mono le_rfl le_rfl ?_,h2.update_layout 18 _ ctx.offsets⟩
  unfold corrClock
  gcongr

noncomputable def tryClock (D : Dims) (B M I : ℕ) :=
  ((Candidate.digitClock D M I + ((2*M+5)+(uClock D M I+corrClock D M I))) +
    Candidate.assembleTime D M I) + Candidate.acceptClock D B M

theorem tryProgram {D : Dims} {M I B r : ℕ} (ctx : Candidate.Room D M I) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b)) (hb : b rB1 = 1) (hz : b rZ ≤ D.N*D.K)
    (hB : B ≤ D.K) (h1 : 1 ≤ M) : ∃ c : Fin 64 → ℕ,
    Cert (MVM.compile (simTryKeyC D (uC D) B r)) (layout M D.N D.K b) (layout M D.N D.K c) (tryClock D B M I) ∧
    RingInputs M D.N D.K (layout M D.N D.K c) := by
  obtain ⟨dp,hd⟩ := Candidate.digitProgram ctx b h hb hz
  let d := Candidate.digits D M b
  let v := (setting D).E.W*(D.K*(D.N*D.K))
  have fields := digitsTailResult_fields D M (Candidate.rows D M b)
  have vd : d rDq = v := fields.1
  have hv : v ≤ M := by have := ctx.source; dsimp only [v]; omega
  have cp := layout_copy_update M D.N D.K d hd.top 17 rDq
  have hw : Function.update d 17 (d rDq) ≤ stdX D M M v M M := by
    apply le_stdX
    · intro t
      by_cases ht : t = 17
      · subst t; simpa using top_of_inputs hd rDq
      · rw [Function.update_of_ne ht]; exact top_of_inputs hd t
    · exact (fields.2.1.trans hb).le
    · exact fields.2.2.1.le.trans hz
    · exact top_of_inputs hd 14
    · simpa only [Function.update_self] using vd.le
    · exact top_of_inputs hd 18
    · exact top_of_inputs hd 19
  have base := stdX_inputs D M h.dimension h.width h1 h.ring M v M M le_rfl hv le_rfl le_rfl
  have u := correctionVector ctx h.ring h.dimension h.width h1 M v M M le_rfl hv le_rfl le_rfl
  obtain ⟨mat,hm⟩ := corr ctx v base (Enum.list (α := ZIdxS D)).length (Enum.list (α := PIdxS D)).length
    ctx.sizes.digits ctx.sizes.candidate
  obtain ⟨a,ha⟩ := Candidate.assemble ctx _ hm rfl le_rfl ctx.source
  have henc : codecSize (keyEnc D) ≤ M := (Nat.mul_le_mul_right _ ctx.sizes.output).trans ctx.offsets
  obtain ⟨acc,hacc⟩ := Candidate.accept D B r M _ ha rfl le_rfl h1 hB (ctx.sizes.candidate.trans ctx.indices) henc
  exact ⟨_,((dp.seq ((cp.mono le_rfl (layout_mono _ _ _ hw) le_rfl).seq (u.seq mat))).seq a).seq acc,hacc⟩

end AdvancedEncryption.ExpLUT.Asymptotic.SimCandidate
