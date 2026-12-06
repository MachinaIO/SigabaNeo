import PE.Impl.ExpLUT.Asymptotic.EncFamilyCore
import PE.Impl.ExpLUT.Asymptotic.EncFamilyRounds
import PE.Impl.ExpLUT.Asymptotic.EncLoaderLayout
import PE.Impl.ExpLUT.Asymptotic.EncTailSweep

/-! Encryption core clock on the output lengths of the production loader. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym
open AdvancedEncryption.ExpLUT.Prog.EncW AdvancedEncryption.ExpLUT.Prog.EncTight

set_option maxHeartbeats 600000 in
attribute [local irreducible] PolyCost in
theorem loaded_clock {m : ℕ → ℕ} (hm : PolyCost m 6) (l : ℕ → Fin 326 → ℕ)
    (hl : ∀ n i, l n i ≤ m n) :
    PolyCost (fun n => timeBoundT (map coreTape (encCoreP (dims n)))
      (lenBoundT (encInitP (dims n)) (l n))) 18 := by
  let M n := max (max (m n) (((encInitOps (dims n)).map InitOp.cost).sum)) (2^22)
  have hM : PolyCost M 6 := (hm.max initializer_length_degree).max (.const _)
  let ρ n := inputs (M n) n
  have rowCost := (((PolyCost.const 2).mul hM).add (.const 3)).mul
    (((input_degrees hM).polyCost (work mrowP σME)).weaken row_sweep_degree)
  have h := rowCost.add ((rounds_degree helper_sweep_degree hM).add
    ((rounds_degree automorphism_sweep_degree hM).add (tail_degree hM)))
  apply h.mono
  intro n
  have hm' : m n ≤ M n := (le_max_left ..).trans (le_max_left ..)
  have hi := initB_spec (M n) (encInitOps (dims n)) (fun op hop => by
    have hs := initOp_cost_le_sum op _ hop
    have hsum : ((encInitOps (dims n)).map InitOp.cost).sum ≤ M n :=
      (le_max_right ..).trans (le_max_left ..)
    omega) (l n) (fun _ => M n) (fun i => (hl n i).trans hm') (fun i => (hl n _).trans hm')
  let lifted (i : Fin 321) := le_min (hi.2.1 (coreTape i)) (hi.1 i)
  have hW : 2^22 ≤ M n := le_max_right ..
  apply (core_from_phases (dims n) (ρ n) (phase_layout cert_mrowE _)
    (helperInitialized n _ hW) (autInitialized n _ hW) (tail_layout _)
    (by simp [ρ,openSlots,bnd,aSet,aGet,σHE,pTop,pEval,mEval,inputs,top])
    (by simp [ρ,openSlots,bnd,aSet,aGet,σAE,pTop,pEval,mEval,inputs,top])
    (by simp [ρ,bnd,aGet,σTE,pTop,pEval,mEval,inputs,top])
    _ hi.2.1 (fun i => (lifted _).trans (rowBox n _ _ i))
    (fun i => (lifted _).trans (helperBox n _ _ i))
    (fun i => (lifted _).trans (automorphismBox n _ _ i))
    (fun i => (lifted _).trans (tailBox n _ _ i))).1

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
