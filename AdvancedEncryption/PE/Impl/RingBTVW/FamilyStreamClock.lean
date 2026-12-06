import PE.Impl.RingBTVW.FamilyCost
import SigabaNeoStd.Machines.Prog.FrameFamilyCost
import PE.Impl.RingBTVW.Prog.WfB2STime

/-! Polynomial clocks for the entire register-stream calculation, on any
polynomial input length. This also covers malformed raw words. -/
namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo.Tape.Sym
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.ValVM SigabaNeo.Tape.Prog SigabaNeo.Tape.Prog.KST
  SigabaNeo.Tape.Prog.StepT SigabaNeo.Lattices.Algo SigabaNeo.Lattices SigabaNeo.Tape.XProg
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.WB2

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem stable_compile {H} {P : SigabaNeo.Tape.Prog 132} (cert : StepCert H P)
    (hp : P.NoGrow) (c : Code) : stable (compileA cert c).toX = true := by
  induction c <;> simp only [compileA]
  all_goals first
    | rfl
    | split_ifs <;> rfl
    | simpa only [XAst.toX, stable, Bool.and_eq_true, Prog.NoGrow] using hp
    | simp_all [XAst.toX, stable, show inP.noGrowB = true from rfl, show outP.noGrowB = true from rfl, Prog.NoGrow]

private theorem poly_count (w : ℕ) : PolyRun (fun _ => .prog (countP w)) := by
  intro m hm
  refine ⟨fun n => SigabaNeo.Tape.Prog.countT w (m n) (m n + m n + m n + m n + m n + w), fun n => 2*m n + w,
    by unfold SigabaNeo.Tape.Prog.countT; fun_prop, by fun_prop, fun n l hl => ?_⟩
  have hin : l ≤ ![m n, m n, m n, m n, m n] := by intro i; fin_cases i <;> exact hl _
  obtain ⟨hs,ht⟩ := bounds_countP w _ _ _ _ _ l hin
  refine ⟨ht,fun i => (hs i).trans ?_⟩
  fin_cases i <;> simp <;> omega

private theorem poly_cap (w : ℕ) : PolyRun (fun _ => XProg.capN w) := by
  intro m hm
  refine ⟨fun n => (2*w+1)*(4*max (m n) w+12) +
    capLT w (m n+m n+max (m n) w+m n+w+1), fun n => m n+w+1,
    by unfold capLT; fun_prop, by fun_prop, fun n l hl => ?_⟩
  have hin : l ≤ ![m n,m n,m n,m n,m n] := by intro i; fin_cases i <;> exact hl _
  obtain ⟨ht,hs⟩ := ph_capN w _ _ _ _ _ l hin
  have hsup : supB ![m n,m n,m n,m n,m n] ≤ m n :=
    XProg.supB_le_of (fun i => by fin_cases i <;> exact le_rfl)
  refine ⟨ht.trans (by dsimp only; gcongr),fun i => (hs i).trans ?_⟩
  fin_cases i <;> simp <;> omega

theorem poly_putW {k} (t : Fin k) {w : ℕ → List Bool}
    (h : PolynomiallyBounded (fun n => (w n).length)) :
    PolyRun (fun n => RingBTVW.Prog.putW t (w n)) := by
  intro m hm
  refine ⟨fun n => ((w n).length+1)*(2*(m n+(w n).length+1)+3),_,by fun_prop,hm.add h,fun n l hl => ?_⟩
  obtain ⟨ht,hs⟩ := ph_putW t (w n) (fun _ => m n) l hl
  have hsup := supB_const_le (k := k) (m n)
  refine ⟨ht.trans (by dsimp only; gcongr),fun i => (hs i).trans ?_⟩
  simp only [Function.update_apply]; split_ifs <;> omega

/-- Literal lists are appended to a sequence of phases. Each individual binary
literal has polynomial cost when its numerical value is polynomial. -/
private theorem poly_template_cons {k} {i c : Fin k} {rest : ℕ → List (Fin k × ℕ)} {f : ℕ → ℕ}
    (hc : c ≠ i) (hf : PolynomiallyBounded f) (hr : PolyRun (fun n => tmplP c (rest n))) :
    PolyRun (fun n => tmplP c ((i,f n)::rest n)) :=
  (PolyRun.literal i c hc hf).seq hr

private theorem runTR_family : PolyRun (fun _ => runTR) :=
  PolyRun.of_stable (stable_compile (nocert (simStepP ginvTopP)) rfl fhatFullCR)
private theorem runGR_family : PolyRun (fun _ => runGR) :=
  PolyRun.of_stable (stable_compile (nocert (simStepP ginvGswP)) rfl gswFullCR)

open Lean Meta Elab Tactic in
private partial def streamPhases : TacticM Unit := withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOf ``PolyRun do
    if goal.isAppOf ``PolynomiallyBounded then evalTactic (← `(tactic| fun_prop))
    else evalTactic (← `(tactic| decide))
    return
  let f := goal.getAppArgs.back!
  let p := ((mkApp f (mkNatLit 0)).headBeta).consumeMData
  let tac ← match p.getAppFn.constName? with
    | some ``XProg.seq => `(tactic| apply PolyRun.seq)
    | some ``XProg.frame => `(tactic| apply PolyRun.frame)
    | some ``runTR => `(tactic| exact runTR_family)
    | some ``runGR => `(tactic| exact runGR_family)
    | some ``XProg.capN => `(tactic| exact poly_cap _)
    | some ``RingBTVW.Prog.putW => `(tactic| apply poly_putW)
    | some ``tmplP =>
      if p.getAppArgs.back!.isAppOf ``List.cons then `(tactic| apply poly_template_cons)
      else `(tactic| exact PolyRun.of_stable rfl)
    | some ``XProg.prog =>
      if p.getAppArgs.back!.isAppOf ``countP then `(tactic| exact poly_count _)
      else `(tactic| exact PolyRun.of_stable rfl)
    | _ => throwError "Unrecognized stream phase {p.getAppFn}"
  evalTactic tac
  let gs ← getUnsolvedGoals
  for g in gs do
    setGoals [g]
    streamPhases
  setGoals []

open Lean Elab Tactic in
elab "stream_phases" : tactic => streamPhases

theorem polynomial_stream : PolyRun stream := by
  unfold stream wfB2S wfBodyS prepTS prepGS cntS prepTRest prepGRest keyPrep
  simp only [tmpl31, WB2.stepT, WB2.stepG, wordsT, wordsG, keyT, List.cons_append, List.nil_append,
    VT, VG, lenA, nPos]
  simp only [show ∀ n, (config n).d = columns n from fun _ => rfl]
  stream_phases

end AdvancedEncryption.RingBTVW.Family
