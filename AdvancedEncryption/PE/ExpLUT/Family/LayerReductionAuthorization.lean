import PE.ExpLUT.Family.LayerReductionKeyOracle

namespace AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup.Authorization
open SigabaNeo SigabaNeo.Tape PE.TapeBanks PE.BranchingProgram AdvancedEncryption.ExpLUT.Prog
open Tape.Prog

private noncomputable def inspect {S : ℕ} (hS : 0 < S) (t : ℕ) : Tape.Prog 5 :=
  (cp (Fin.natAdd 3 (0 : Fin 2)) (Fin.castAdd 2 (0 : Fin 3))).seq
    (second 3 ((Tape.Prog.prim (.cons (1 : Fin 2) true)).seq (TableFormat.checkTables hS t)))

private def eval (S t : ℕ) : Tape.Prog 3 :=
  (cp 2 0).seq ((clr 0).seq (StateWalk.authorized S t))

noncomputable def program {S : ℕ} (hS : 0 < S) (t : ℕ) : Tape.Prog 5 :=
  (inspect hS t).seq ((Tape.Prog.ifBlank (Fin.natAdd 3 (1 : Fin 2)) (putW 0 [false]) (first 2 (eval S t))).seq
    (setTapes (fun _ => []) ((List.finRange 5).filter (· ≠ 0))))

theorem cert {S : ℕ} (hS : 0 < S) (t : ℕ) : Deterministic (program hS t) := by
  have pre : Deterministic (inspect hS t) := (Deterministic.prim _).seq (((Deterministic.prim _).seq
    ⟨(TableFormat.check_properties hS t).1,(TableFormat.check_properties hS t).2.1⟩).right _)
  have yes : Deterministic (first 2 (eval S t)) := ((Deterministic.prim _).seq
    ((Deterministic.prim _).seq (StateWalk.authorized_ok S t))).left _
  exact pre.seq ((show Deterministic (.ifBlank (Fin.natAdd 3 (1 : Fin 2)) (putW 0 [false]) (first 2 (eval S t))) from
    ⟨⟨wf_putW ..,yes.1⟩,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,yes.2⟩⟩).seq ⟨setTapes_wf ..,setTapes_det ..⟩)

theorem law (S t : ℕ) (hS : 0 < S) (i : CInst (dimensions (address S) (t+1)))
    (word : List Bool) (x : Growing.Attribute (t+1)) :
    (program hS t).law (io2 (R := 3) word (Growing.encAttribute (t+1) x) []) =
      PMF.pure (io2 (R := 3) [(rawSpec S t hS i).auth word x] [] []) := by
  classical
  let attr := Growing.encAttribute (t+1) x
  let l : Store 3 := ![word,attr,[]]
  let rs := (TableFormat.checkTables hS t).run (![word,[true]] : Store 2)
  have start : (inspect hS t).run (io2 (R := 3) word attr []) = banks l rs := by
    have ini : io2 (R := 3) word attr [] = banks l (fun _ : Fin 2 => []) := by funext j; fin_cases j <;> rfl
    rw [ini,inspect,run_seq,copy_to_second,second_run,run_seq,run_prim]
    apply congrArg (fun v => banks l ((TableFormat.checkTables hS t).run v))
    funext j; fin_cases j <;> rfl
  let branch : Tape.Prog 5 := .ifBlank (Fin.natAdd 3 (1 : Fin 2)) (putW 0 [false]) (first 2 (eval S t))
  have out : branch.run (banks l rs) 0 = [(rawSpec S t hS i).auth word x] := by
    have flag : rs 1 = if TableFormat.valid hS t word then [true] else [] := TableFormat.check_tables_run hS t _
    have idx : banks l rs (Fin.natAdd 3 (1 : Fin 2)) = rs 1 := rfl
    dsimp only [branch]
    rw [run_ifBlank,idx,flag]
    change _ = [decide (PE.Authorized (U := Growing.univ S hS (t+1)) (linearUseParams (t+1))
      (implementation S hS (t+1)) word x)]
    rw [propext (authorized_iff hS _ rfl word x)]
    by_cases ok : TableFormat.valid hS t word = true
    · obtain ⟨F,eq⟩ := (TableFormat.valid_iff hS t word).mp ok
      have iff : (∃ f, word = predicateWord hS (t+1) f ∧ Growing.output hS (t+1) f x = false) ↔
          Growing.output hS (t+1) F x = false := by
        constructor
        · rintro ⟨f,h,e⟩; exact (predicateWord_injective hS (t+1) (eq.trans h)) ▸ e
        · intro h; exact ⟨F,eq.symm,h⟩
      rw [propext iff]
      simp only [ok,ite_true,List.cons_ne_nil,ite_false,first_run,eval,run_seq,run_copy,run_clear]
      have ini : Function.update (Function.update l 2 (l 0)) 0 [] = ![[],attr,matrixTableWord hS F] := by
        funext j; fin_cases j <;> first | rfl | exact eq.symm
      rw [ini]
      change (StateWalk.authorized S t).run _ 0 = _
      rw [StateWalk.authorized_run]; cases Growing.output hS (t+1) F x <;> simp
    · have no : ¬ ∃ f, word = predicateWord hS (t+1) f ∧ Growing.output hS (t+1) f x = false := by
        rintro ⟨f,h,_⟩; exact ok ((TableFormat.valid_iff ..).mpr ⟨f,h.symm⟩)
      simp [ok,no,run_putW]
  rw [Tape.Prog.law_eq_run_of_coinFree _ (cert hS t).2]
  apply congrArg PMF.pure
  rw [program,run_seq,start,run_seq,setTapes_run]
  funext j
  by_cases h : j = 0
  · subst j; simpa [io2,branch] using out
  · have hj : j.val ≠ 0 := fun e => h (Fin.ext e)
    simp [io2,h,hj]

end AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup.Authorization
