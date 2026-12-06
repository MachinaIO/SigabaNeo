import SigabaNeoStd.Machines.Prog.RunDegree
import PE.Impl.RingBTVW.FamilyStreamClock
import PE.Impl.RingBTVW.Params.FamilyDegrees

open SigabaNeo
local macro "degree_tree" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible exact PolyCost.const _
  | with_reducible apply PolyCost.add
  | with_reducible apply PolyCost.mul
  | with_reducible apply PolyCost.max
  | with_reducible apply PolyCost.pow
  | with_reducible apply PolyCost.sub
  | with_reducible apply PolyCost.size)
local macro "degree_bound" : tactic => `(tactic| (apply PolyCost.weaken <;> first | (degree_tree; done) | decide))

namespace SigabaNeo.Tape.XProg
theorem RunAt.weakenTime {k a b b'} {p : ℕ → XProg k} (h : RunAt a b p) (hb : b ≤ b') :
    RunAt a b' p := by
  intro m hm
  obtain ⟨t,s,ht,hs,hp⟩ := h m hm
  exact ⟨t,s,ht.weaken hb,hs,hp⟩

theorem literal22 {k} (t c : Fin k) (hct : c ≠ t) {f : ℕ → ℕ} (hf : PolyCost f 22) :
    RunAt 22 44 (fun n => natP t c (f n)) := by
  intro m hm
  let s n := max (m n) (f n)
  have hs : PolyCost s 22 := by simpa only [Nat.max_self] using hm.max hf
  have clock := ((((PolyCost.const 2).mul hf).add (PolyCost.const 1)).mul
    (((PolyCost.const 4).mul hs).add (PolyCost.const 12))).weaken
    (show (max (0+22) 0)+(max (0+22) 0) ≤ 44 by decide)
  refine ⟨fun n => (2*f n+1)*(4*s n+12),s,clock,hs,fun n l hl => ?_⟩
  have large (i) : l i ≤ s n := (hl i).trans (le_max_left ..)
  have hn : f n ≤ s n := le_max_right ..
  obtain ⟨hlen,ht⟩ := natP_bounds hct (f n) l (s n) large hn
  refine ⟨ht,fun i => (hlen i).trans ?_⟩
  simp only [natB]; split_ifs <;> first | exact hn | exact max_le (large _) hn | exact large _

end SigabaNeo.Tape.XProg
namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo.Tape.Sym
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.ValVM SigabaNeo.Tape.Prog SigabaNeo.Tape.Prog.KST
  SigabaNeo.Tape.Prog.StepT SigabaNeo.Lattices.Algo SigabaNeo.Lattices SigabaNeo.Tape.XProg
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.WB2

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem stable_compile_degree {H} {P : SigabaNeo.Tape.Prog 132} (cert : StepCert H P)
    (hp : P.NoGrow) (c : Code) : stable (compileA cert c).toX = true := by
  induction c <;> simp only [compileA]
  all_goals first
    | rfl
    | split_ifs <;> rfl
    | simpa only [XAst.toX, stable, Bool.and_eq_true, Prog.NoGrow] using hp
    | simp_all [XAst.toX, stable, show inP.noGrowB = true from rfl, show outP.noGrowB = true from rfl, Prog.NoGrow]

private theorem deg_count (w : ℕ) : RunAt 22 44 (fun _ => .prog (countP w)) := by
  intro m hm
  refine ⟨fun n => SigabaNeo.Tape.Prog.countT w (m n) (m n + m n + m n + m n + m n + w), fun n => 2*m n + w,
    by unfold SigabaNeo.Tape.Prog.countT; degree_bound, by degree_bound, fun n l hl => ?_⟩
  have hin : l ≤ ![m n, m n, m n, m n, m n] := by intro i; fin_cases i <;> exact hl _
  obtain ⟨hs,ht⟩ := bounds_countP w _ _ _ _ _ l hin
  refine ⟨ht,fun i => (hs i).trans ?_⟩
  fin_cases i <;> simp <;> omega

private theorem deg_cap (w : ℕ) : RunAt 22 44 (fun _ => XProg.capN w) := by
  intro m hm
  refine ⟨fun n => (2*w+1)*(4*max (m n) w+12) +
    capLT w (m n+m n+max (m n) w+m n+w+1), fun n => m n+w+1,
    by unfold capLT; degree_bound, by degree_bound, fun n l hl => ?_⟩
  have hin : l ≤ ![m n,m n,m n,m n,m n] := by intro i; fin_cases i <;> exact hl _
  obtain ⟨ht,hs⟩ := ph_capN w _ _ _ _ _ l hin
  have hsup : supB ![m n,m n,m n,m n,m n] ≤ m n :=
    XProg.supB_le_of (fun i => by fin_cases i <;> exact le_rfl)
  refine ⟨ht.trans (by dsimp only; gcongr),fun i => (hs i).trans ?_⟩
  fin_cases i <;> simp <;> omega

theorem deg_putW {k} (t : Fin k) {w : ℕ → List Bool}
    (h : PolyCost (fun n => (w n).length) 22) :
    RunAt 22 44 (fun n => RingBTVW.Prog.putW t (w n)) := by
  intro m hm
  have upper := (h.add (PolyCost.const 1)).mul
    (((PolyCost.const 2).mul ((hm.add h).add (PolyCost.const 1))).add (PolyCost.const 3))
  have clock : PolyCost (fun n => ((w n).length + 1)*(2*(m n+(w n).length+1)+3)) 44 :=
    upper.weaken (by decide)
  have output : PolyCost (fun n => m n+(w n).length) 22 := by
    simpa only [Nat.max_self] using hm.add h
  refine ⟨fun n => ((w n).length+1)*(2*(m n+(w n).length+1)+3),
    fun n => m n+(w n).length,clock,output,fun n l hl => ?_⟩
  obtain ⟨ht,hs⟩ := ph_putW t (w n) (fun _ => m n) l hl
  have hsup := supB_const_le (k := k) (m n)
  refine ⟨ht.trans (by dsimp only; gcongr),fun i => (hs i).trans ?_⟩
  simp only [Function.update_apply]; split_ifs <;> omega

private theorem deg_template_cons {k t} {i c : Fin k} {rest : ℕ → List (Fin k × ℕ)} {f : ℕ → ℕ}
    (hc : c ≠ i) (hf : PolyCost f 22) (ht : 44 ≤ t) (hr : RunAt 22 t (fun n => tmplP c (rest n))) :
    RunAt 22 t (fun n => tmplP c ((i,f n)::rest n)) :=
  ((literal22 i c hc hf).weakenTime ht).seq hr

private theorem runTR_degree : RunAt 22 352 (fun _ => runTR) :=
  RunAt.stable (stable_compile_degree (nocert (simStepP ginvTopP)) rfl fhatFullCR) (by decide +kernel)
private theorem runGR_degree : RunAt 22 352 (fun _ => runGR) :=
  RunAt.stable (stable_compile_degree (nocert (simStepP ginvGswP)) rfl gswFullCR) (by decide +kernel)

open SigabaNeo.Encode SigabaNeo.Lattices

/-- Tree depth grows at most linearly for any polynomial input dimensions.
This small bound is used when the depth is loaded into an actual repetition counter. -/
theorem treeHeight_linear {f g : ℕ → ℕ} {a b} (hf : PolyCost f a) (hg : PolyCost g b) :
    PolyCost (fun n => treeHeight (f n) (g n)) 1 := by
  have hprod := (((PolyCost.const 2).mul hg).mul hf).add (PolyCost.const 1)
  obtain ⟨C,hC⟩ := hprod
  let d := max (0+b+a) 0
  refine ⟨C+d,fun n => ?_⟩
  unfold treeHeight
  simp only [Fintype.card_prod,Fintype.card_fin,pow_one]
  apply Nat.clog_le_of_le_pow
  calc 2 * g n * f n + 1 ≤ C * (n+1)^d := hC n
       _ ≤ 2^C * (2^(n+1))^d := Nat.mul_le_mul (Nat.lt_two_pow_self.le)
          (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
       _ = 2^(C+(n+1)*d) := by rw [pow_add 2 C, pow_mul]
       _ ≤ 2^((C+d)*(n+1)) := by
         apply Nat.pow_le_pow_right (by decide)
         nlinarith [Nat.zero_le (C*n)]

private theorem treeDegree {f g : ℕ → ℕ} {a b} (hf : PolyCost f a) (hg : PolyCost g b) :
    PolyCost (fun n => treeHeight (f n) (g n)) (a+b) := by
  unfold treeHeight
  simp only [Fintype.card_prod, Fintype.card_fin]
  apply PolyCost.mono (g := fun n => 2*g n*f n+1)
  · simpa only [Nat.zero_add,Nat.max_zero,Nat.add_comm b a] using (((PolyCost.const 2).mul hg).mul hf).add (PolyCost.const 1)
  · exact fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

local macro "layout_degree" : tactic => `(tactic| (
  have hr := ringUpper
  have hw := widthUpper
  have hk := digitsUpper
  have hc := columnsUpper
  have ht := treeDegree hr hk
  have ht' := treeDegree hr (widthUpper.add (PolyCost.const 1))
  try simp only [offB, offW, offPsi, offR, lenPsi, lenPK, lenKA, lenZ, lenT, lenCj,
    lPsi, fixLen, fencLen, wEnc, rmTEnc, rmEnc, matTEnc, eEnc, pkEnc, ctEnc,
    rowL, matEnc, Enum.length_prod, Algo.len_fin, Prog.len_col, Prog.len_trap,
    Prog.len_Attr, Prog.len_Index, Prog.len_AI, nBI, List.length_replicate,
    show ∀ n, (config n).d = columns n from fun _ => rfl]
  degree_bound))

/-- Combined literal budget for the two register preparations. -/
noncomputable def registerTemplates (n : ℕ) :=
  let N := degree n
  let K := modulusBits n
  let k := digits n
  let d := columns n
  let c := config n
  let h := digit_capacity n
  [tmpl31 N K k d, stepT N K k d, wordsT N K k d 512 (offB c) (offW h c) (offPsi h c),
    stepG N K k d, wordsG N K k d 512 (offPsi h c) (offR h c) (offPsi h c + nA*lenPsi N K k)]

noncomputable def registerBudget (n : ℕ) :=
  (((registerTemplates n).flatten.map Prod.snd).sum)

theorem register_budget_degree : PolyCost registerBudget 22 := by
  unfold registerBudget registerTemplates
  simp only [tmpl31,WB2.stepT,stepG,wordsT,wordsG,VT,VG,lenA,nBI,nPos,List.flatten_cons,
    List.flatten_nil,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Prod.snd]
  layout_degree

theorem register_budget_covers {n : ℕ} {l : List (Fin 256 × ℕ)} (hl : l ∈ registerTemplates n) :
    ∀ p ∈ l, p.2 ≤ registerBudget n := by
  intro p hp
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨p,List.mem_flatten.mpr ⟨l,hl,hp⟩,rfl⟩)

open Lean Meta Elab Tactic in
private partial def streamDegreePhases : TacticM Unit := withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOf ``RunAt do
    if goal.isAppOf ``PolyCost then
      try evalTactic (← `(tactic| layout_degree))
      catch ex => throwError "Polynomial input {goal}: {ex.toMessageData}"
    else evalTactic (← `(tactic| decide))
    return
  let f := goal.getAppArgs.back!
  let p := ((mkApp f (mkNatLit 0)).headBeta).consumeMData
  let tac ← match p.getAppFn.constName? with
    | some ``XProg.seq => `(tactic| apply RunAt.seq)
    | some ``XProg.frame => `(tactic| apply RunAt.frame)
    | some ``runTR => `(tactic| exact runTR_degree)
    | some ``runGR => `(tactic| exact runGR_degree)
    | some ``XProg.capN => `(tactic| exact (deg_cap _).weakenTime (by decide))
    | some ``RingBTVW.Prog.putW => `(tactic| exact (deg_putW _ ((PolyCost.const _).weaken (Nat.zero_le 22))).weakenTime (by decide))
    | some ``tmplP =>
      if p.getAppArgs.back!.isAppOf ``List.cons then `(tactic| apply deg_template_cons)
      else `(tactic| exact RunAt.stable rfl (by decide +kernel))
    | some ``XProg.prog =>
      if p.getAppArgs.back!.isAppOf ``countP then `(tactic| exact (deg_count _).weakenTime (by decide))
      else `(tactic| exact RunAt.stable rfl (by decide +kernel))
    | _ => throwError "Unrecognized stream phase {p.getAppFn}"
  evalTactic tac
  let gs ← getUnsolvedGoals
  for g in gs do
    setGoals [g]
    streamDegreePhases
  setGoals []

open Lean Elab Tactic in
elab "stream_degree_phases" : tactic => streamDegreePhases

theorem keyPrep_degree : RunAt 22 44 (fun n =>
    keyPrep (degree n) (modulusBits n) (digits n) (columns n)) := by
  unfold keyPrep
  simp only [keyT,VT,VG,lenA,nPos]
  stream_degree_phases

theorem top_prep_space : RunAt 22 352 (fun n => prepTS (digit_capacity n) (config n) (2^50) 512) := by
  unfold prepTS cntS prepTRest
  simp only [tmpl31, WB2.stepT, wordsT, List.cons_append, List.nil_append,VT,lenA]
  simp only [show ∀ n, (config n).d = columns n from fun _ => rfl]
  stream_degree_phases

theorem predicate_prep_space : RunAt 22 352 (fun n => prepGS (digit_capacity n) (config n) (2^50) 512) := by
  unfold prepGS cntS prepGRest
  simp only [tmpl31, WB2.stepG, wordsG, List.cons_append, List.nil_append,VG,lenA,nPos]
  simp only [show ∀ n, (config n).d = columns n from fun _ => rfl]
  stream_degree_phases

theorem stream_degree : RunAt 22 352 stream := by
  unfold stream wfB2S wfBodyS prepTS prepGS cntS prepTRest prepGRest keyPrep
  simp only [tmpl31, WB2.stepT, WB2.stepG, wordsT, wordsG, keyT, List.cons_append, List.nil_append,
    VT, VG, lenA, nPos]
  simp only [show ∀ n, (config n).d = columns n from fun _ => rfl]
  stream_degree_phases

end AdvancedEncryption.RingBTVW.Family
