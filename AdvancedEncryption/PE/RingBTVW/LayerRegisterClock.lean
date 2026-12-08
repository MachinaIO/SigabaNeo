import PE.RingBTVW.LayerRowClock
import PE.RingBTVW.LayerGateInitialization

namespace AdvancedEncryption.RingBTVW.LayerProgram.RegisterCost

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym SigabaNeo.Tape.ValVM

private def compileWord (c : Code) := (compileA cipherGswCert c).toX.flat

/-- Physical register operations before and after the arithmetic step of one GSW gate. -/
inductive Access where
  | prepare | finish

def Access.program : Access → Tape.Prog 256
  | .prepare =>
    let words : List Code := [.mv JD GS TW, .mv JW GS TW, rdC IA, .mv JW GS TW, rdC IB, .cp RES TSl]
    words.foldr (fun c rest => (compileWord c).seq rest)
      ((map (fIn 1 IA) inP).seq (map (fIn 2 IB) inP))
  | .finish => (map (fOut RES) outP).seq (compileWord (ofList [.cp OUTW RES, wrC]))

private def layout : Asg := List.ofFn fun i : Fin 256 => if i = tWd TW then SpecT.pN else pTop
private def summary (a : Access) := absRun 6 a.program layout
private def count (a : Access) := ((summary a).map Prod.snd).getD []

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
attribute [local irreducible] PolyCost

private theorem certified (a : Access) : summary a =
    some (((summary a).map Prod.fst).getD [],count a) ∧ pDegree [17,1] (count a) ≤ 18 := by
  cases a <;> constructor <;> decide +kernel

/-- Both sides of the arithmetic call have physical clock O(n^35), including
both register reads, operand transfers, and register write-back. -/
theorem access_clock {k} (e : Fin 256 ↪ Fin k) (a : Access) (l : ℕ → Fin k → ℕ)
    (peak : PolyCost (fun n => supB (l n)) 17)
    (width : PolyCost (fun n => l n (e (tWd TW))) 1) :
    PolyCost (fun n => (map e a.program).timeBoundT (l n)) 35 := by
  let env n := [supB (l n),l n (e (tWd TW))]
  have vars : Degrees env [17,1] := .cons peak (.cons width .nil)
  apply ((((PolyCost.const 2).mul peak).add (PolyCost.const 3)).mul
    ((vars.polyCost (count a)).weaken (certified a).2)).mono
  intro n
  apply ((absRun_sound 6 a.program (certified a).1) (env n) _ e e.injective _ _ (le_supB _)).2
  intro i
  change _ ≤ pEval (env n) (aGet layout i.val)
  simp only [aGet,layout,List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,
    dite_true,Option.getD_some,Fin.eta]
  by_cases h : i = tWd TW
  · subst i; simp [env,SpecT.pN,SpecT.mo,pEval,mEval]
  · simpa [h,env,pTop,pEval,mEval] using le_supB (l n) (e i)

/-- The loaders install the compiler's address width on the two physical banks. -/
theorem loaded_widths (S n : ℕ) (hS : 0 < S) :
    let out := (BggLoaderCost.familyLoaders S n).lenBoundT (Decryption.circuitEntry S hS n)
    out (DecLayout.bggPort (tWd TW)) = operandWidth S n ∧
      out (DecLayout.gswPort (tWd TW)) = operandWidth S n := by
  let m := parameterIndex S n
  have h := BggLoaderCost.static_lengths S n (Family.degree m) (Family.modulusBits m)
    (Family.columns m) (tWd TW) (by decide) (by decide) (Decryption.circuitEntry S hS n)
  have w (N K count V slot : ℕ) (one zero : List Bool) :
      (wireTemplates S n N K count V slot one zero TW).length = operandWidth S n :=
    List.length_replicate ..
  simpa only [bggTemplate,gswTemplate,enc_tWd,w] using h

def gswBody := compileWord (rBodyX (.mv JD GS TW) (.gate RES IA IB))
private def step := map tS (simStepP ginvGswP)

/-- Exact clock of one interpreter round on its physical bank. -/
theorem body_clock {k} (e : Fin 256 ↪ Fin k) (l : Fin k → ℕ) :
    let a := map e (Access.program .prepare)
    let b := map e step
    let c := map e (Access.program .finish)
    (map e gswBody).timeBoundT l = a.timeBoundT l + b.timeBoundT (a.lenBoundT l) +
      c.timeBoundT (b.lenBoundT (a.lenBoundT l)) := by
  intro a b c
  change _ + (_ + (_ + (_ + (_ + (_ + ((_ + (_ + (_ + _))) + _)))))) =
    (_ + (_ + (_ + (_ + (_ + (_ + (_ + _))))))) + _ + (_ + _)
  exact (show ∀ x y z u v w i j g o f : ℕ,
    x+(y+(z+(u+(v+(w+((i+(j+(g+o)))+f)))))) =
    (x+(y+(z+(u+(v+(w+(i+j)))))))+g+(o+f) from by intros; omega) _ _ _ _ _ _ _ _ _ _ _

private def operandLayout : Asg := List.ofFn fun i : Fin 256 => if i = tTV then SpecT.pN else pTop
private def prepared := absRun 6 (Access.program .prepare) operandLayout
private def outputs := (prepared.map Prod.fst).getD []

private theorem operands : prepared = some (outputs,(prepared.map Prod.snd).getD []) ∧
    aGet outputs (tS 1).val = SpecT.pN ∧ aGet outputs (tS 2).val = SpecT.pN := by
  constructor <;> decide +kernel

private theorem prepare_preserves (i : Fin 132) (h1 : i ≠ 1) (h2 : i ≠ 2) :
    (Access.program .prepare).Preserves (tS i) := by
  have h : ∀ i : Fin 132, i ≠ 1 → i ≠ 2 → (Access.program .prepare).preservesB (tS i) = true := by
    decide +kernel
  exact preserves_of_preservesB (h i h1 h2)

private theorem prepare_inputs {k} (e : Fin 256 ↪ Fin k) (l : Fin k → ℕ) (bs : Fin 132 → ℕ)
    (fits : ∀ i, l (e (tS i)) ≤ bs i)
    (v1 : l (e tTV) ≤ bs 1) (v2 : l (e tTV) ≤ bs 2) :
    ∀ i, (map e (Access.program .prepare)).lenBoundT l (e (tS i)) ≤ bs i := by
  let env := [supB l,l (e tTV)]
  have input (i : Fin 256) : l (e i) ≤ bnd env operandLayout i := by
    change _ ≤ pEval env (aGet operandLayout i.val)
    simp only [aGet,operandLayout,List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,
      dite_true,Option.getD_some,Fin.eta]
    by_cases h : i = tTV
    · subst i; simp [env,SpecT.pN,SpecT.mo,pEval,mEval]
    · simpa [h,env,pTop,pEval,mEval] using le_supB l (e i)
  have out := ((absRun_sound 6 _ operands.1) env k e e.injective l input (le_supB l)).1
  intro i
  by_cases h1 : i = 1
  · subst i; apply le_trans (out _); simpa [bnd,operands.2.1,env,SpecT.pN,SpecT.mo,pEval,mEval] using v1
  by_cases h2 : i = 2
  · subst i; apply le_trans (out _); simpa [bnd,operands.2.2,env,SpecT.pN,SpecT.mo,pEval,mEval] using v2
  rw [lenBoundT_map_apply,lenBoundT_of_preserves _ _ (prepare_preserves i h1 h2)]
  exact fits i

private theorem access_peak {k} (e : Fin 256 ↪ Fin k) (a : Access) (l : ℕ → Fin k → ℕ)
    (peak : PolyCost (fun n => supB (l n)) 17) :
    PolyCost (fun n => supB ((map e a.program).lenBoundT (l n))) 17 := by
  have keep : a.program.NoGrow := by cases a <;> decide +kernel
  exact peak.mono fun _ => Finset.sup_le fun _ _ => lenBoundT_le_const _ (keep.map _) (le_supB _) _

/-- The physical register access and arithmetic certificates bound one complete GSW
instruction at any round satisfying the gate and address invariants. -/
theorem gsw_body_upper {k} (S : ℕ) (e : Fin 256 ↪ Fin k) (l : ℕ → Fin k → ℕ)
    (peak : PolyCost (fun n => supB (l n)) 17)
    (width : PolyCost (fun n => l n (e (tWd TW))) 1)
    (fits : ∀ n i, l n (e (tS i)) ≤ bnd (cipherStepEnv S n) StepT.σStG2 i)
    (v1 : ∀ n, l n (e tTV) ≤ bnd (cipherStepEnv S n) StepT.σStG2 (1 : Fin 132))
    (v2 : ∀ n, l n (e tTV) ≤ bnd (cipherStepEnv S n) StepT.σStG2 (2 : Fin 132))
    (ref : ∀ n, (n+1)^10 ≤ l n (e (tS 89))) :
    PolyCost (fun n => (map e gswBody).timeBoundT (l n)) 35 := by
  let u := eS.trans e
  let a n := (map e (Access.program .prepare)).lenBoundT (l n)
  let p := map u (simStepP ginvGswP)
  let b n := p.lenBoundT (a n)
  have ha := access_peak e .prepare l peak
  have href (n) : (n+1)^10 ≤ a n (u 89) := by
    change _ ≤ (map e (Access.program .prepare)).lenBoundT _ (e (tS 89))
    rw [lenBoundT_map_apply,lenBoundT_of_preserves _ _ (prepare_preserves 89 (by decide) (by decide))]
    exact ref n
  have gate := gsw_physical_clock S u a (fun n => prepare_inputs e _ _ (fits n) (v1 n) (v2 n)) ha href
  have keep := (stepSpec_simGsw 1 1 1 1).noGrow
  have hb : PolyCost (fun n => supB (b n)) 17 :=
    ha.mono fun _ => Finset.sup_le fun _ _ => lenBoundT_le_const _ (keep.map _) (le_supB _) _
  have w n : b n (e (tWd TW)) = l n (e (tWd TW)) := by
    have away (j : Fin 132) : u j ≠ e (tWd TW) := fun eq => by
      have h := congrArg Fin.val (e.injective eq); change j.val = 133+113 at h; omega
    change (map u _).lenBoundT _ _ = _
    rw [lenBoundT_of_preserves _ _ (preserves_map_of_not_mem away _)]
    exact (lenBoundT_map_apply e _ _ _).trans
      (lenBoundT_of_preserves _ _ (preserves_of_preservesB (by decide +kernel)) _)
  have after := access_clock e .finish b hb (width.mono fun n => (w n).le)
  apply (((access_clock e .prepare l peak width).add gate).add after).mono
  intro n
  rw [body_clock]
  simp only [step,map_map]
  exact le_rfl

private theorem finish_inputs {k} (e : Fin 256 ↪ Fin k) (l : Fin k → ℕ) (i : Fin 132) :
    (map e (Access.program .finish)).lenBoundT l (e (tS i)) ≤ l (e (tS i)) := by
  rw [lenBoundT_map_apply]
  have stay : ∀ j : Fin 132, 3 ≤ j.val → (Access.program .finish).preservesB (tS j) = true := by decide +kernel
  by_cases h : 3 ≤ i.val
  · exact (lenBoundT_of_preserves _ _ (preserves_of_preservesB (stay i h)) _).le
  have low : i = 0 ∨ i = 1 ∨ i = 2 := by
    have small : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    exact small.imp Fin.ext (Or.imp Fin.ext Fin.ext)
  rcases low with rfl | rfl | rfl
  all_goals
    let tail := compileWord (ofList [.cp OUTW RES,wrC])
    change tail.lenBoundT ((map (fOut RES) outP).lenBoundT _) _ ≤ _
    rw [lenBoundT_of_preserves _ tail (preserves_of_preservesB (by decide +kernel))]
    exact Nat.zero_le _

private theorem body_gate_outputs {k} (e : Fin 256 ↪ Fin k) (l : Fin k → ℕ) (env : List ℕ)
    (fits : ∀ i, l (e (tS i)) ≤ bnd env StepT.σStG2 i)
    (v1 : l (e tTV) ≤ bnd env StepT.σStG2 (1 : Fin 132))
    (v2 : l (e tTV) ≤ bnd env StepT.σStG2 (2 : Fin 132)) :
    ∀ i, (map e gswBody).lenBoundT l (e (tS i)) ≤ bnd env StepT.σStG2 i := by
  let u := eS.trans e
  let a := (map e (Access.program .prepare)).lenBoundT l
  let b := (map u (simStepP ginvGswP)).lenBoundT a
  have out := (gate_outputs u env a).2 (prepare_inputs e l _ fits v1 v2)
  intro i
  exact (finish_inputs e b i).trans (out i)

private theorem gswBody_keeps (j : Fin 256) (which : j = tTV ∨ j = tWd TW ∨ j = tS 89) :
    gswBody.Preserves j := by
  rcases which with rfl | rfl | rfl <;> apply preserves_of_preservesB <;> decide +kernel

private def gswCounter {k} (e : Fin 256 ↪ Fin k) := e (tWd GCNT)

/-- Bounds at the join of all rounds in the GSW interpreter. This is the
actual per-tape length vector the compiled loop charges. -/
private theorem loop_gate_invariant {k} (e : Fin 256 ↪ Fin k) (l : Fin k → ℕ) (env : List ℕ)
    (fits : ∀ i, l (e (tS i)) ≤ bnd env StepT.σStG2 i)
    (v1 : l (e tTV) ≤ bnd env StepT.σStG2 (1 : Fin 132))
    (v2 : l (e tTV) ≤ bnd env StepT.σStG2 (2 : Fin 132)) :
    let out := (loop (gswCounter e) (map e gswBody)).lenBoundT l
    (∀ i, out (e (tS i)) ≤ bnd env StepT.σStG2 i) ∧
      ∀ j, j = tTV ∨ j = tWd TW ∨ j = tS 89 → out (e j) = l (e j) := by
  let c := gswCounter e
  let p := map e gswBody
  have neq (j) (h : j = tTV ∨ j = tWd TW ∨ j = tS 89) : e j ≠ c := by
    apply e.injective.ne
    rcases h with rfl | rfl | rfl <;> decide
  have preserved (j) (hj : j = tTV ∨ j = tWd TW ∨ j = tS 89) :
      p.Preserves (e j) := (preserves_map e.injective j _).2 (gswBody_keeps j hj)
  have keep (j) (hj : j = tTV ∨ j = tWd TW ∨ j = tS 89) (t : ℕ) :
      ((loopStepT c p)^[t] l) (e j) = l (e j) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply',loopStepT,lenBoundT_of_preserves _ _ (preserved j hj),
        tailB,Function.update_of_ne (neq j hj),ih]
  constructor
  · intro i
    change (Finset.range (l c + 1)).sup (fun j => ((loopStepT c p)^[j] l) (e (tS i))) ≤ _
    apply Finset.sup_le
    intro t _
    have all_tapes : ∀ r i, ((loopStepT c p)^[r] l) (e (tS i)) ≤ bnd env StepT.σStG2 i := by
      intro r
      induction r with
      | zero => exact fits
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        apply body_gate_outputs e _ env
        · exact fun i => (tailB_le _ _ _).trans (ih i)
        · exact (tailB_le _ _ _).trans ((keep _ (Or.inl rfl) r).le.trans v1)
        · exact (tailB_le _ _ _).trans ((keep _ (Or.inl rfl) r).le.trans v2)
    exact all_tapes t _
  · intro j hj
    exact lenBoundT_of_preserves (e j) (loop c p) ⟨Ne.symm (neq j hj),preserved j hj⟩ l

/-- The complete loop charges at most one degree beyond one instruction. -/
theorem gsw_loop_upper {k} (S : ℕ) (e : Fin 256 ↪ Fin k) (l : ℕ → Fin k → ℕ)
    (peak : PolyCost (fun n => supB (l n)) 17)
    (width : PolyCost (fun n => l n (e (tWd TW))) 1)
    (count : PolyCost (fun n => l n (e (tWd GCNT))) 1)
    (fits : ∀ n i, l n (e (tS i)) ≤ bnd (cipherStepEnv S n) StepT.σStG2 i)
    (v1 : ∀ n, l n (e tTV) ≤ bnd (cipherStepEnv S n) StepT.σStG2 (1 : Fin 132))
    (v2 : ∀ n, l n (e tTV) ≤ bnd (cipherStepEnv S n) StepT.σStG2 (2 : Fin 132))
    (ref : ∀ n, (n+1)^10 ≤ l n (e (tS 89))) :
    PolyCost (fun n => (loop (e (tWd GCNT)) (map e gswBody)).timeBoundT (l n)) 36 := by
  let c := e (tWd GCNT)
  let p := map e gswBody
  let out n := (loop c p).lenBoundT (l n)
  have inv n := loop_gate_invariant e (l n) _ (fits n) (v1 n) (v2 n)
  let st := stepSpec_simGsw 1 1 1 1
  have ng : p.NoGrow := (noGrow_flat_compileA cipherGswCert
    (show VStep _ _ _ _ from ⟨st.noGrow,st.pre_upd,st.run_eq,st.len⟩) _).map _
  have ambient : PolyCost (fun n => supB (out n)) 17 :=
    peak.mono fun _ => Finset.sup_le fun _ _ =>
      lenBoundT_le_const (loop c p) ng (le_supB _) _
  have body := gsw_body_upper S e out ambient
    (width.mono fun n => ((inv n).2 _ (Or.inr (Or.inl rfl))).le) (fun n => (inv n).1)
    (fun n => ((inv n).2 _ (Or.inl rfl)).le.trans (v1 n))
    (fun n => ((inv n).2 _ (Or.inl rfl)).le.trans (v2 n))
    (fun n => (ref n).trans_eq ((inv n).2 _ (Or.inr (Or.inr rfl))).symm)
  have round := ((((PolyCost.const 2).mul ambient).add (PolyCost.const 3)).add body).add (PolyCost.const 1)
  apply ((count.mul round).add (PolyCost.const 2)).mono
  intro n
  apply timeBoundT_loop_le c p (l n)
  intro j hj
  exact (roundTimeT_mono (timeBoundT_mono p) c (le_iterSupT (loopStepT c p) hj.le (l n))).trans
    (roundTimeT_le p c (out n))

private def entry : Tape.Prog 256 :=
  (compileWord (.clr PADS)).seq ((compileWord (.cp JW TW)).seq (compileWord (.cp JD TW)))

private theorem fixed_clock {k} (p : Tape.Prog k) (hf : p.LoopFree) (l : ℕ → Fin k → ℕ)
    (h : PolyCost (fun n => supB (l n)) 17) : PolyCost (fun n => p.timeBoundT (l n)) 17 :=
  ((PolyCost.const p.pcount).mul (((PolyCost.const 2).mul (h.add (PolyCost.const p.pcount))).add
    (PolyCost.const 5))).mono fun _ => (timeBoundT_le_timeBound ..).trans (timeBound_le_pcount p hf _)

private def gp : Fin 256 ↪ Fin 796 :=
  ⟨DecLayout.gswPort,fun _ _ h => Fin.ext (by simpa [DecLayout.gswPort] using congrArg Fin.val h)⟩
private def bp : Fin 256 ↪ Fin 796 :=
  ⟨DecLayout.bggPort,fun _ _ h => Fin.ext (by simpa [DecLayout.bggPort] using congrArg Fin.val h)⟩

private noncomputable abbrev loaded (S n : ℕ) (hS : 0 < S) :=
  (BggLoaderCost.familyLoaders S n).lenBoundT (Decryption.circuitEntry S hS n)
private noncomputable abbrev before (S n : ℕ) (hS : 0 < S) :=
  (map bp (bggProgram (Family.degree (parameterIndex S n))
    (Family.modulusBits (parameterIndex S n)))).lenBoundT (loaded S n hS)

/-- Complete physical GSW register interpreter after the BGG machine in Dec. -/
noncomputable def gswClock (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  (map gp gswProgram).timeBoundT (before S n hS)

private theorem gsw_clock_eq (l : Fin 796 → ℕ) :
    let a := map gp entry
    let loopP := loop (gp (tWd GCNT)) (map gp gswBody)
    (map gp gswProgram).timeBoundT l = a.timeBoundT l + loopP.timeBoundT (a.lenBoundT l) +
      (map gp (compileWord .nop)).timeBoundT (loopP.lenBoundT (a.lenBoundT l)) := by
  intro a p
  exact (show ∀ i j k r z : ℕ, i+(j+(k+(r+z))) = (i+(j+k))+r+z from by intros; omega) _ _ _ _ _

theorem gsw_clock_upper (S : ℕ) (hS : 0 < S) : PolyCost (gswClock S hS) 36 := by
  let l n := before S n hS
  let a := map gp entry
  let start n := a.lenBoundT (l n)
  let c := gp (tWd GCNT)
  let p := map gp gswBody
  have space : PolyCost (fun n => supB (l n)) 17 :=
    (FieldCost.projection_after_loop S bp (fun n => loaded S n hS) (BggLoaderCost.both_loader_bounds S hS).2).2
  have noG : entry.NoGrow := by decide +kernel
  have init := fixed_clock a ⟨trivial,trivial,trivial⟩ l space
  have peak : PolyCost (fun n => supB (start n)) 17 :=
    space.mono fun _ => Finset.sup_le fun _ _ => lenBoundT_le_const a (noG.map gp) (le_supB _) _
  have same (n) (j : Fin 256) (kept : entry.Preserves j) : start n (gp j) = loaded S n hS (gp j) := by
    have sep (i : Fin 256) : bp i ≠ gp j := by
      intro eq
      have h := congrArg Fin.val eq
      change 256+(28+i.val) = 256+(28+(256+j.val)) at h; omega
    exact (lenBoundT_map_apply gp entry (l n) j).trans
      ((lenBoundT_of_preserves j entry kept _).trans (lenBoundT_of_preserves _ _ (preserves_map_of_not_mem sep _) _))
  have localKeep : ∀ i : Fin 132, entry.preservesB (tS i) = true := by decide +kernel
  have word n : start n (gp (tWd TW)) = operandWidth S n :=
    (same n _ (preserves_of_preservesB (by decide +kernel))).trans (loaded_widths S n hS).2
  have gc n : start n c = 3+n*(S*1020) := (same n _ (preserves_of_preservesB (by decide +kernel))).trans
    (BggLoaderCost.circuit_counts S n hS).2
  have cnt := (PolyCost.const 3).add (PolyCost.index.mul (PolyCost.const (S*1020)))
  have width : PolyCost (operandWidth S) 1 :=
    (((PolyCost.index.mul (PolyCost.const 8)).add (PolyCost.const 1))).add cnt
  have fits n i := ((same n _ (preserves_of_preservesB (localKeep i))).le).trans ((loaded_gate_inputs S n hS).2 i)
  have ref n := (BggLoaderCost.circuit_reference S n hS).2.trans_eq
    (same n _ (preserves_of_preservesB (localKeep 89))).symm
  have v (n) (i : Fin 132) (hi : i = 1 ∨ i = 2) :
      start n (gp tTV) ≤ bnd (cipherStepEnv S n) StepT.σStG2 i := by
    rw [same n tTV (preserves_of_preservesB (by decide +kernel))]
    let m := parameterIndex S n
    have h := (BggLoaderCost.static_lengths S n (Family.degree m) (Family.modulusBits m)
      (Family.columns m) tTV (by decide) (by decide) (Decryption.circuitEntry S hS n)).2
    refine h.le.trans ?_
    simp only [gswTemplate,enc_tTV,List.length_replicate]
    rcases hi with rfl | rfl
    all_goals change _ ≤ pEval [0,Family.degree m,Family.modulusBits m,Family.modulusBits m+1,1] StepT.pVG
    all_goals simp [lenA,StepT.pVG,pEval,mEval]; ring_nf; exact le_rfl
  have time := gsw_loop_upper S gp start peak (width.mono fun n => (word n).le)
    (cnt.mono fun n => (gc n).le) fits (fun n => v n 1 (Or.inl rfl)) (fun n => v n 2 (Or.inr rfl)) ref
  let st := stepSpec_simGsw 1 1 1 1
  have ng : p.NoGrow := (noGrow_flat_compileA cipherGswCert
    (show VStep _ _ _ _ from ⟨st.noGrow,st.pre_upd,st.run_eq,st.len⟩) _).map _
  have endSpace : PolyCost (fun n => supB ((loop c p).lenBoundT (start n))) 17 :=
    peak.mono fun _ => Finset.sup_le fun _ _ => lenBoundT_le_const (loop c p) ng (le_supB _) _
  exact ((init.add time).add (fixed_clock (map gp (compileWord .nop)) (by trivial) _ endSpace)).mono
    fun n => (gsw_clock_eq (l n)).le

/-- The full Dec clock outside the BGG interpreter, including the GSW interpreter. -/
noncomputable def remainder (S : ℕ) (hS : 0 < S) (n : ℕ) :=
  gswClock S hS n + Decryption.otherClock S hS n

theorem decryption_clock (S n : ℕ) (hS : 0 < S) :
    (Decryption.machine S n hS).time = FieldCost.loadedClock S hS n + remainder S hS n := by
  rw [Decryption.clock_split]
  exact Nat.add_assoc _ _ _

theorem remainder_tight (S : ℕ) (hS : 0 < S) :
    TightCost (remainder S hS) (.polynomial 41 (by decide)) := by
  have upper : PolyCost (remainder S hS) 41 := (gsw_clock_upper S hS).add (Decryption.otherClock_upper S hS)
  apply TightCost.of_polynomial _ (upper.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  have hit : FieldCost.projectionClock S hS n ≤ Decryption.otherClock S hS n := by
    dsimp only [Decryption.otherClock]; omega
  have low : n^41 ≤ remainder S hS n :=
    (FieldCost.projection_lower S n hS).trans (hit.trans (Nat.le_add_left ..))
  rw [one_mul]
  convert (show (n : ℝ)^41 ≤ (remainder S hS n : ℝ) from by exact_mod_cast low) using 1
  norm_num

end AdvancedEncryption.RingBTVW.LayerProgram.RegisterCost
