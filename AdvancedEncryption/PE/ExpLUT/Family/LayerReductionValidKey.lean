import PE.ExpLUT.Family.LayerReductionKeyMaterial

namespace AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup.ValidKey
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM PE.TapeBanks
  PE.BranchingProgram AdvancedEncryption.ExpLUT.Prog
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private def load (src : Fin 363) (dst : Fin 107) : Tape.Prog 470 :=
  Tape.Prog.cp (Fin.natAdd 363 dst) (Fin.castAdd 107 src)

private abbrev installed (D : Dims) (_b : ℕ) (w : St) (pk query : List Bool) : Store 107 :=
  banks (MVM.enc D.N D.K w) (![pk,query] : Store 2)

private theorem writeReg (D : Dims) (b : ℕ) (w : St) (pk query v : List Bool) (r : Fin 64) :
    Function.update (installed D b w pk query) (rowBank (tR r)) v =
      installed D b (Function.update w r v) pk query := by
  unfold installed MVM.enc
  rw [← MVM.update_tR]
  funext j
  induction j using Fin.addCases (m := 105) (n := 2) with
  | left i =>
    change Function.update (banks _ (![pk,query] : Store 2)) (Fin.castAdd 2 (tR r)) v (Fin.castAdd 2 i) = _
    by_cases h : i = tR r
    · subst i; simp [banks]
    · simp [banks,Function.update_of_ne h,Function.update_of_ne ((Fin.castAdd_injective 105 2).ne h)]
  | right i =>
    have ne : Fin.natAdd 105 i ≠ rowBank (tR r) := by
      intro h; have e := congrArg Fin.val h; change 105+i.val = 41+r.val at e; omega
    simp [Function.update_of_ne ne,banks,Fin.addCases_right]

private noncomputable def install (D : Dims) (b : ℕ) : Tape.Prog 470 :=
  (second 363 (setTapes (installed D b (rowTemplates D b) [] []) (List.finRange 107))).seq <|
  (load 0 105).seq <| (load 359 106).seq <| (load 359 (rowBank (tR rCs))).seq (load 360 (rowBank (tR 2)))

private theorem install_run (D : Dims) (b : ℕ) (pk attr query stream : List Bool) (old : Store 107) :
    let l := KeyMaterial.output pk attr query stream
    (install D b).run (banks l old) = banks l (installed D b (staged D b query stream) pk query) := by
  intro l
  let w := rowTemplates D b
  have saved : Function.update (Function.update (installed D b w [] []) 105 pk) 106 query =
      installed D b w pk query := by
    funext j
    induction j using Fin.addCases (m := 105) (n := 2) with
    | left i =>
      have ne₁ : Fin.castAdd 2 i ≠ 105 := by intro h; have e := congrArg Fin.val h; change i.val = 105 at e; omega
      have ne₂ : Fin.castAdd 2 i ≠ 106 := by intro h; have e := congrArg Fin.val h; change i.val = 106 at e; omega
      simp [Function.update_of_ne ne₁,Function.update_of_ne ne₂,banks]
    | right i => fin_cases i <;> rfl
  have templ : (setTapes (installed D b w [] []) (List.finRange 107)).run old = installed D b w [] [] := by
    rw [setTapes_run]; funext; simp
  simp only [install,load,Tape.Prog.run_seq,second_run,copy_to_second]
  rw [templ]
  change banks l (Function.update (Function.update (Function.update (Function.update
    (installed D b w [] []) 105 pk) 106 query) (rowBank (tR rCs)) query) (rowBank (tR 2)) stream) = _
  rw [saved,writeReg,writeReg]; rfl

private def right : Fin 107 ↪ Fin 470 := ⟨Fin.natAdd 363, by
  intro x y h; apply Fin.ext; simpa using congrArg Fin.val h⟩

abbrev resultPort := right (rowBank (tR 19))
private abbrev width {α : Type} {n : ℕ} (_ : FixedEnc α n) := n

/-- Valid adaptive query, from sampled words and a runtime transition table to one key tape. -/
noncomputable def program (D : Dims) (S t : ℕ) : XProg 470 :=
  .seq (.prog (first 107 (KeyMaterial.program D S t))) <| .seq (.prog (install D (address S))) <|
  .seq (.frame right (readyKey D S t)) (.prog (Tape.Prog.prependN (width (mpkEncAt D (t+1))) 0 resultPort 1 2))

theorem wf (D : Dims) (S t : ℕ) : (program D S t).WF :=
  ⟨((KeyMaterial.program_ok D S t).left 107).1,
    ⟨(Deterministic.right 363 ⟨setTapes_wf ..,setTapes_det ..⟩).1, trivial,trivial,trivial,trivial⟩,
    readyKey_wf ..,Tape.Prog.wf_prependN ..⟩

theorem law (S t : ℕ) (hS : 0 < S) (F : Growing.Program S (t+1))
    (s : Raw (dimensions (address S) (t+1)) (t+1)) (i : CInst (dimensions (address S) (t+1))) :
    let D := dimensions (address S) (t+1)
    let input := KeyMaterial.input ((wordEnc D (t+1)).enc s) (matrixTableWord hS F)
    ((program D S t).law (banks input (fun _ : Fin 107 => []))).map (fun out => out resultPort) =
      (rawSpec S t hS i).key s (predicateWord hS (t+1) F) := by
  intro D input
  let v := PublicEntry.sampledView S t s
  let pk := (mpkEncAt D (t+1)).enc v.1
  let attr := Growing.encAttribute (t+1) s.1
  let query := matrixTableWord hS F
  let stream := MVM.encL D.N D.K ((seRestL D).flatMap (sePkOf D hS F v.1 v.2 (fun j => (s.1 j).val)
    (AdvancedEncryption.ExpLUT.progOf s.2.2.2.2.2.2)))
  let l := KeyMaterial.output pk attr query stream
  let r := installed D (address S) (staged D (address S) query stream) pk query
  have ins : Deterministic (install D (address S)) :=
    (Deterministic.right 363 ⟨setTapes_wf ..,setTapes_det ..⟩).seq
      ((Deterministic.prim _).seq ((Deterministic.prim _).seq ((Deterministic.prim _).seq (Deterministic.prim _))))
  rw [program,XProg.law_seq,XProg.law_prog,Tape.Prog.law_eq_run_of_coinFree _ ((KeyMaterial.program_ok D S t).left 107).2,
    PMF.pure_bind,first_run,KeyMaterial.run S t hS F s i,XProg.law_seq,XProg.law_prog,
    Tape.Prog.law_eq_run_of_coinFree _ ins.2,PMF.pure_bind,install_run,XProg.law_seq,XProg.law_frame]
  change (((readyKey D S t).law (fun j => banks l r (right j))).map (embedF right (banks l r)) |>.bind _).map _ = _
  have proj : (fun j => banks l r (right j)) = r := by funext; simp [right,banks,Fin.addCases_right]
  rw [proj,PMF.bind_map,PMF.map_bind]
  have leftPort (state : Store 107) (j : Fin 363) :
      embedF right (banks l r) state (Fin.castAdd 107 j) = l j := by
    rcases embedF_cases right (banks l r) state (Fin.castAdd 107 j) with h | ⟨k,he,_⟩
    · simpa [banks] using h.2
    · have e := congrArg Fin.val he; change 363+k.val = j.val at e; omega
  have finalStep (state : Store 107) :
      let st := embedF right (banks l r) state
      ((XProg.prog (Tape.Prog.prependN (width (mpkEncAt D (t+1))) 0 resultPort 1 2)).law st).map
        (fun out => out resultPort) = PMF.pure (pk ++ state (rowBank (tR 19))) := by
    intro st
    have zero : st 0 = pk := leftPort state 0
    have one : st 1 = [] := leftPort state 1
    have two : st 2 = [] := leftPort state 2
    rw [XProg.law_prog,Tape.Prog.law_prependN _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) _ (zero ▸ (mpkEncAt D (t+1)).length v.1) one two,PMF.pure_map,Function.update_self,zero]
    simp [st,resultPort]
  simp only [Function.comp_apply,finalStep]
  exact readyKey_law S t hS s i F r (by funext j; change banks _ _ (Fin.castAdd 2 j) = _; simp only [banks,Fin.addCases_left]; rfl) rfl rfl

end AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup.ValidKey
