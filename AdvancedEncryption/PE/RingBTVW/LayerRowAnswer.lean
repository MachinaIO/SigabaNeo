import PE.RingBTVW.LayerRowMatrix
import SigabaNeoStd.Machines.Pack.Restrict

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Tape
open Tape.Prog Fresh Family PE.BranchingProgram PE.TapeBanks RingBTVW.Prog

variable (S t : ℕ)
local notation "n" => (t+1)
local notation "m" => (parameterIndex S n)
local notation "N" => (degree m)
local notation "K" => (modulusBits m)
local notation "k" => (digits m)
local notation "d" => (columns m)
local notation "cfg" => (config m (predicateBound S n))

private noncomputable abbrev codec := publicCodec n (digit_capacity m) cfg
private noncomputable abbrev width := fixLen (codec S t)
private noncomputable def sampleStore (pub mat : List Bool) :=
  simTryStore N K k d (width S t) (tryConfig m) pub mat

private theorem sampleStore_inputs (pub mat : List Bool) :
    Function.update (Function.update (sampleStore S t [] []) 1 pub) 2 mat = sampleStore S t pub mat := by
  funext i
  by_cases a : i = 1
  · subst i; rfl
  by_cases b : i = 2
  · subst i; rfl
  simp only [Function.update_of_ne a,Function.update_of_ne b]
  have h₁ : i.val ≠ 1 := fun h => a (Fin.ext h)
  have h₂ : i.val ≠ 2 := fun h => b (Fin.ext h)
  unfold sampleStore simTryStore tryStore
  split
  · rfl
  · split <;> first | rfl | contradiction

/-- Calculate the trapdoor, extract the public key and place both words into
the initialized random sampler. All inputs other than the selected state and
query are fixed or scratch. -/
noncomputable def prepareAnswer : Tape.Prog 634 :=
  let matrices := (queryMatrixProgram S t).seq (first 540 (appendP (3 : Fin 4) 0 (width S t)))
  let copy (src : Fin 544) (dst : Fin 90) := cp (Fin.natAdd 544 dst) (Fin.castAdd 90 src)
  (first 90 matrices).seq <| (second 544 (setTapes (sampleStore S t [] []) (List.finRange 90))).seq <|
    (copy 3 1).seq (copy 2 2)

private abbrev samplerPorts : Fin 90 ↪ Fin 634 :=
  ⟨Fin.natAdd 544,Fin.natAdd_injective ..⟩

noncomputable def queryAnswerProgram : Tape.Prog 634 :=
  (prepareAnswer S t).seq (Tape.Prog.map samplerPorts ProgKey.keyTrySimCoinsP)

theorem prepareAnswer_cert : (prepareAnswer S t).WF ∧ (prepareAnswer S t).CoinFree :=
  wf_coinFree_seq (first_cert _ (wf_coinFree_seq (queryMatrix_cert ..)
    (first_cert _ ⟨Tape.Prog.wf_appendP ..,Tape.Prog.coinFree_appendP ..⟩)))
    (wf_coinFree_seq (second_cert _ ⟨setTapes_wf ..,setTapes_det ..⟩) (wf_coinFree_seq ⟨trivial,rfl⟩ ⟨trivial,rfl⟩))

theorem queryAnswer_wf : (queryAnswerProgram S t).WF :=
  ⟨(prepareAnswer_cert S t).1, Tape.Prog.WF.map samplerPorts.injective ProgKey.wf_keyTrySimCoinsP⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem prepareAnswer_run (v : KeyWitness S t) (pk ct) (w : List Bool) (scratch : Store 540) (old : Store 90) :
    let raw := (selectedCodec S t).enc ((pk,ct),v)
    let pub := (codec S t).enc pk
    let e := RegisterExecution.decoded S n w
    let mat := colsW N K k d (simKeyMat (S := ringAt m n) v.Rm (inputBits v.attributeBits) v.W v.Ψ pk.Bj e.predicate)
    ∃ next : Store 544, (prepareAnswer S t).run (banks (banks ![raw,w,[],[]] scratch) old) =
      banks next (sampleStore S t pub mat) := by
  intro raw pub e mat
  obtain ⟨s,hs⟩ := selectedMatrixRows_run S t e v pk ct (List.finRange d) [] scratch
  simp only [List.nil_append,pack_rows] at hs
  have pubField : raw.take (width S t) = pub := by
    change List.take _ (((pub ++ _) ++ _)) = pub
    have len : width S t = pub.length := ((codec S t).length pk).symm
    rw [len,List.append_assoc,List.take_left]
  have matrixRun : (queryMatrixProgram S t).run (banks ![raw,w,[],[]] scratch) = banks ![raw,e.word,mat,[]] s := by
    rw [queryMatrixProgram,run_seq,first_run,decodeSelectedQuery_run]
    exact hs
  simp only [prepareAnswer,run_seq,first_run,second_run,copy_to_second,matrixRun,setTapes_run,List.mem_finRange,ite_true]
  let before : Store 4 := ![raw,e.word,mat,[]]
  change ∃ next : Store 544, banks (banks ((appendP 3 0 (width S t)).run before) s)
    (Function.update (Function.update (sampleStore S t [] []) 1 (((appendP 3 0 (width S t)).run before) 3))
      2 (((appendP 3 0 (width S t)).run before) 2)) = _
  refine ⟨banks ((appendP (3 : Fin 4) 0 (width S t)).run before) s,?_⟩
  rw [run_appendP (by decide)]
  have HP : before 0 = raw := rfl
  have HM : before 2 = mat := rfl
  have HE : before 3 = [] := rfl
  simp only [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0),Function.update_self,
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),
    HP,HE,HM,pubField,List.nil_append,sampleStore_inputs]

/-- Output distribution for every length-admissible query to the selected
oracle, including malformed predicates. The matrices are constructed within
the program before the sampler draws its random bits. -/
theorem queryAnswer_law (v : KeyWitness S t) (pk ct) (w : List Bool) (fits : w.length ≤ predicateBound S n)
    (scratch : Store 540) (old : Store 90) :
    let raw := (selectedCodec S t).enc ((pk,ct),v)
    ((queryAnswerProgram S t).law (banks (banks ![raw,w,[],[]] scratch) old)).map (fun s => s (samplerPorts 0)) =
      v.rawAnswer pk w := by
  intro raw
  obtain ⟨next,h⟩ := prepareAnswer_run S t v pk ct w scratch old
  let pub := (codec S t).enc pk
  let e := RegisterExecution.decoded S n w
  let mat := colsW N K k d (simKeyMat (S := ringAt m n) v.Rm (inputBits v.attributeBits) v.W v.Ψ pk.Bj e.predicate)
  let init := sampleStore S t pub mat
  change (prepareAnswer S t).run _ = banks next init at h
  rw [queryAnswerProgram,law_seq,law_eq_run_of_coinFree _ (prepareAnswer_cert S t).2,h,PMF.pure_bind,law_map]
  have project : (fun j => banks next init (samplerPorts j)) = init := by funext j; simp [samplerPorts,banks,Fin.addCases_right]
  rw [project]
  have answer := sampled_key_answer S t v pk w fits
  dsimp only at answer
  have len : pub.length = width S t := (codec S t).length pk
  change ProgKey.keyTrySimCoinsP.law (simTryStore N K k d pub.length (tryConfig m) pub mat) = _ at answer
  rw [len] at answer
  change ProgKey.keyTrySimCoinsP.law init = (v.rawAnswer pk w).map (Function.update init 0) at answer
  rw [answer,PMF.map_comp,PMF.map_comp]
  simp only [Function.comp_def,embedF_apply_self,Function.update_self]
  exact PMF.map_id _

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private def finishAnswer : Tape.Prog 634 :=
  (cp 0 (samplerPorts 0)).seq (setTapes (fun _ => []) ((List.finRange 634).filter (· != 0)))

private theorem finishAnswer_law (s : Store 634) :
    finishAnswer.law s = PMF.pure (io2 (R := 632) (s (samplerPorts 0)) [] []) := by
  rw [law_eq_run_of_coinFree _ (show finishAnswer.CoinFree from
    (wf_coinFree_seq ⟨trivial,rfl⟩ ⟨setTapes_wf ..,setTapes_det ..⟩ :
      finishAnswer.WF ∧ finishAnswer.CoinFree).2)]
  congr 1
  funext j
  by_cases h : j = 0
  · subst j; simp [finishAnswer,run_seq,setTapes_run,run_copy,io2]
  · have hz : j.val ≠ 0 := fun e => h (Fin.ext e)
    simp [finishAnswer,run_seq,setTapes_run,run_copy,io2,h,hz]

/-- The key handler on a predicate word. Long words receive the empty answer; every other word
uses the simulated trapdoor sampler. -/
noncomputable def rawKeyProgram : Tape.Prog 634 :=
  let guard := (cp 2 1).seq (tailsP 2 (predicateBound S n))
  guard.seq <| (.ifBlank 2 (queryAnswerProgram S t) (clr (samplerPorts 0)) : Tape.Prog 634).seq finishAnswer

/-- The key handler on the component's two input tapes: the table word is rewritten into a
predicate word first, so that words that are no table words receive the empty answer. -/
noncomputable def selectedKeyProgram : Tape.Prog 634 :=
  (TableFront.prepP S n 1 2 3).seq (rawKeyProgram S t)

private theorem finish_width_le_clock (l : Fin 634 → ℕ) :
    finishAnswer.lenBoundT l 0 ≤ finishAnswer.timeBoundT l := by
  have width := le_supB l (samplerPorts 0)
  change (setTapes (fun _ : Fin 634 => []) ((List.finRange 634).filter (· != 0))).lenBoundT
    ((cp 0 (samplerPorts 0)).lenBoundT l) 0 ≤ (cp 0 (samplerPorts 0)).timeBoundT l + _
  rw [setTapes_lengths]
  simp only [List.mem_filter,bne_self_eq_false,Bool.false_eq_true,and_false,ite_false]
  change l (samplerPorts 0) ≤ (2*(supB l + _) + 3) + _
  omega

/-- The final copy charges a sweep of the tape holding the answer. This pays
for the output width even on malformed queries and oversized input tapes. -/
theorem selectedKey_width_le_clock (l : Fin 634 → ℕ) :
    (selectedKeyProgram S t).lenBoundT l 0 ≤ (selectedKeyProgram S t).timeBoundT l := by
  have bound (r p q : Tape.Prog 634) :
      (r.seq (p.seq (q.seq finishAnswer))).lenBoundT l 0 ≤
        (r.seq (p.seq (q.seq finishAnswer))).timeBoundT l := by
    apply (finish_width_le_clock (q.lenBoundT (p.lenBoundT (r.lenBoundT l)))).trans
    exact ((Nat.le_add_left ..).trans (Nat.le_add_left ..)).trans (Nat.le_add_left ..)
  exact bound _ _ _

theorem selectedKey_wf : (selectedKeyProgram S t).WF :=
  ⟨TableFront.prepP_wf ..,⟨trivial,wf_tailsP ..⟩,⟨queryAnswer_wf ..,trivial⟩,trivial,setTapes_wf ..⟩

private theorem input_split (raw w : List Bool) :
    io2 (R := 632) raw w [] = banks (banks ![raw,w,[],[]] (fun _ : Fin 540 => [])) (fun _ : Fin 90 => []) := by
  funext j
  refine Fin.addCases («m» := 544) («n» := 90) (fun a : Fin 544 => ?_) (fun b : Fin 90 => ?_) j
  · refine Fin.addCases («m» := 4) («n» := 540) (fun l : Fin 4 => ?_) (fun r : Fin 540 => ?_) a
    · fin_cases l <;> rfl
    · simp [io2,banks,Fin.addCases_right]; omega
  · simp [io2,banks,Fin.addCases_right]; omega

theorem rawKey_law (v : KeyWitness S t) (pk ct) (w : List Bool) :
    let raw := (selectedCodec S t).enc ((pk,ct),v)
    (rawKeyProgram S t).law (io2 (R := 632) raw w []) =
      (v.rawAnswer pk w).map (fun a => io2 (R := 632) a [] []) := by
  intro raw
  let initial := io2 (R := 632) raw w []
  let guarded := Function.update initial 2 (w.drop (predicateBound S n))
  have guardRun : ((cp (2 : Fin 634) 1).seq (tailsP 2 (predicateBound S n))).law initial = PMF.pure guarded := by
    rw [law_eq_run_of_coinFree _ (show ((cp (2 : Fin 634) 1).seq (tailsP 2 (predicateBound S n))).CoinFree from
      (wf_coinFree_seq (p := cp (2 : Fin 634) 1) ⟨trivial,rfl⟩ ⟨wf_tailsP ..,coinFree_tailsP ..⟩).2)]
    simp only [run_seq,run_copy,run_tailsP,Function.update_self,Function.update_idem]
    rfl
  change (rawKeyProgram S t).law initial = _
  rw [rawKeyProgram,law_seq_pure guardRun,law_seq,Tape.Prog.law_ifBlank]
  have gate : guarded 2 = w.drop (predicateBound S n) := Function.update_self ..
  rw [gate]
  by_cases ok : w.length ≤ predicateBound S n
  · have hd := List.drop_eq_nil_of_le ok
    have restore : guarded = initial := by
      change Function.update initial 2 _ = _
      rw [hd]
      exact Function.update_eq_self 2 initial
    rw [ite_eq_left hd,restore]
    rw [show finishAnswer.law = (fun s => PMF.pure (io2 (R := 632) (s (samplerPorts 0)) [] [])) from funext finishAnswer_law]
    change ((queryAnswerProgram S t).law initial).map (fun s => io2 (R := 632) (s (samplerPorts 0)) [] []) = _
    have response := queryAnswer_law S t v pk ct w ok (fun _ => []) (fun _ => [])
    have hr : ((queryAnswerProgram S t).law initial).map (fun s => s (samplerPorts 0)) = v.rawAnswer pk w := by
      change ((queryAnswerProgram S t).law (io2 (R := 632) raw w [])).map _ = _
      rw [input_split raw w]
      exact response
    exact (PMF.map_comp _ _ _).symm.trans (congrArg (PMF.map (fun a => io2 (R := 632) a [] [])) hr)
  · have hd : w.drop (predicateBound S n) ≠ [] := fun h => ok (List.drop_eq_nil_iff.mp h)
    rw [ite_eq_right hd,law_prim,PMF.pure_bind,finishAnswer_law]
    simp [KeyWitness.rawAnswer,ok,Prim.apply]

theorem selectedKey_law (v : KeyWitness S t) (pk ct) (w : List Bool) :
    let raw := (selectedCodec S t).enc ((pk,ct),v)
    (selectedKeyProgram S t).law (io2 (R := 632) raw w []) =
      (v.answer pk w).map (fun a => io2 (R := 632) a [] []) := by
  intro raw
  have rewrite : (TableFront.prepP S n 1 2 3).law (io2 (R := 632) raw w []) =
      PMF.pure (io2 (R := 632) raw (TableFront.prep S n w) []) := by
    rw [law_eq_run_of_coinFree _ (TableFront.prepP_coinFree ..),
      TableFront.run_prepP S n (by decide) (by decide) (by decide) _ (by simp [io2]) (by simp [io2])]
    congr 1
    funext i
    by_cases h : i = 1
    · subst i; simp [io2]
    · rw [Function.update_of_ne h]
      simp only [io2]
      have : i.val ≠ 1 := fun e => h (Fin.ext e)
      split_ifs <;> simp_all
  rw [selectedKeyProgram,law_seq_pure rewrite]
  exact rawKey_law S t v pk ct _

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
