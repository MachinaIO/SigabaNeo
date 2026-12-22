import PE.RingBTVW.LayerRowBanks

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Tape
open Tape.ValVM Tape.Prog Fresh Family PE.BranchingProgram PE.TapeBanks RingBTVW.Prog

private theorem updateLeft {a b} (l : Store a) (r : Store b) (i : Fin a) (w : List Bool) :
    Function.update (banks l r) (Fin.castAdd b i) w = banks (Function.update l i w) r := by
  funext j
  refine Fin.addCases (fun x => ?_) (fun x => ?_) j
  · by_cases h : x = i
    · subst x; simp [banks]
    · simp [banks,Function.update_of_ne h,Function.update_of_ne ((Fin.castAdd_injective a b).ne h)]
  · have h : Fin.natAdd a x ≠ Fin.castAdd b i := by
      intro eq; have := congrArg Fin.val eq; simp at this; omega
    simp [banks,Fin.addCases_right,Function.update_of_ne h]

private theorem updateRight {a b} (l : Store a) (r : Store b) (i : Fin b) (w : List Bool) :
    Function.update (banks l r) (Fin.natAdd a i) w = banks l (Function.update r i w) := by
  funext j
  refine Fin.addCases (fun x => ?_) (fun x => ?_) j
  · have h : Fin.castAdd b x ≠ Fin.natAdd a i := by
      intro eq; have := congrArg Fin.val eq; simp at this; omega
    simp [banks,Function.update_of_ne h]
  · by_cases h : x = i
    · subst x; simp [banks,Fin.addCases_right]
    · have ne : Fin.natAdd a x ≠ Fin.natAdd a i := by
        intro eq; apply h; apply Fin.ext; have := congrArg Fin.val eq; simpa using this
      simp [banks,Fin.addCases_right,Function.update_of_ne h,Function.update_of_ne ne]

variable (S t : ℕ)
local notation "n" => (t+1)
local notation "m" => (parameterIndex S n)
local notation "N" => (degree m)
local notation "K" => (modulusBits m)
local notation "k" => (digits m)
local notation "d" => (columns m)

private def port (j : Fin 256) : Fin 540 := Fin.natAdd 28 (Fin.castAdd 256 j)
private def emptyBank : Store 256 := fun _ => []

/-- Outer tapes zero and one keep the secret and register word for every row.
Tape two accumulates row words; tape three is the scratch source for the append. -/
noncomputable def appendSelectedRow (i : Fin d) : Tape.Prog 544 :=
  let reset := setTapes (cipherMachineStore N K emptyBank emptyBank) (List.finRange 540)
  let copy (src : Fin 4) (dst : Fin 540) := cp (Fin.natAdd 4 dst) (Fin.castAdd 540 src)
  (second 4 reset).seq <| (copy 0 (port tX0)).seq <| (copy 1 (port (tWd GS))).seq <|
    (second 4 (selectedTrapdoorRow S t i)).seq <|
    (cp (Fin.castAdd 540 (3 : Fin 4)) (Fin.natAdd 4 (0 : Fin 540))).seq
      (first 540 (appendP 2 3 (lenA N K k 1)))

set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
theorem appendSelectedRow_run (e : RegisterExecution S n) (i : Fin d) (v : KeyWitness S t)
    (pk ct) (acc : List Bool) (scratch : Store 540) :
    let raw := (selectedCodec S t).enc ((pk,ct),v)
    let row := rowW N K k (Lattices.rowOf (simKeyMat (S := ringAt m n) v.Rm (inputBits v.attributeBits)
      v.W v.Ψ pk.Bj e.predicate) i)
    ∃ next : Store 540, (appendSelectedRow S t i).run (banks ![raw,e.word,acc,[]] scratch) =
      banks ![raw,e.word,acc ++ row,[]] next := by
  intro raw row
  let init := cipherMachineStore N K emptyBank emptyBank
  have reset : (setTapes init (List.finRange 540)).run scratch = init := by simp [setTapes_run]
  let input := Function.update (Function.update emptyBank tX0 raw) (tWd GS) e.word
  have set (b g : Store 256) (j : Fin 256) (w) :
      Function.update (cipherMachineStore N K b g) (port j) w =
        cipherMachineStore N K (Function.update b j w) g := by
    unfold cipherMachineStore port
    rw [updateRight,updateLeft]
  let processed := (selectedTrapdoorRow S t i).run (cipherMachineStore N K input emptyBank)
  have output : processed 0 = row := selectedTrapdoorRow_run S t e i v pk ct input emptyBank
    (by simp [input,raw,Function.update_of_ne (by decide : tX0 ≠ tWd GS)]) (by simp [input])
  have length : row.length = lenA N K k 1 := length_matW ..
  refine ⟨processed,?_⟩
  simp only [appendSelectedRow,run_seq,second_run,copy_to_second,copy_to_first,first_run]
  rw [reset,set,set]
  change banks ((appendP (2 : Fin 4) 3 (lenA N K k 1)).run
    (Function.update ![raw,e.word,acc,[]] 3 (processed 0))) processed = _
  rw [output,run_appendP (by decide),← length]
  apply congrArg (fun l : Store 4 => banks l processed)
  funext j
  fin_cases j <;> simp

/-- The whole simulated trapdoor matrix on one output tape, from the same two
input words for every row. -/
noncomputable def selectedMatrixRows : List (Fin d) → Tape.Prog 544
  | [] => cp 0 0
  | i::is => (appendSelectedRow S t i).seq (selectedMatrixRows is)

theorem selectedMatrixRows_run (e : RegisterExecution S n) (v : KeyWitness S t) (pk ct) (is : List (Fin d))
    (acc : List Bool) (scratch : Store 540) :
    let raw := (selectedCodec S t).enc ((pk,ct),v)
    let mat := simKeyMat (S := ringAt m n) v.Rm (inputBits v.attributeBits) v.W v.Ψ pk.Bj e.predicate
    ∃ next : Store 540, (selectedMatrixRows S t is).run (banks ![raw,e.word,acc,[]] scratch) =
      banks ![raw,e.word,acc ++ is.flatMap (fun i => rowW N K k (Lattices.rowOf mat i)),[]] next := by
  intro raw mat
  induction is generalizing acc scratch with
  | nil => exact ⟨scratch,by simp [selectedMatrixRows]⟩
  | cons i is ih =>
    obtain ⟨s,hs⟩ := appendSelectedRow_run S t e i v pk ct acc scratch
    rw [selectedMatrixRows,run_seq,hs]
    simpa only [List.flatMap_cons,List.append_assoc] using ih (acc ++ rowW N K k (Lattices.rowOf mat i)) s

theorem selectedMatrix_output (e : RegisterExecution S n) (v : KeyWitness S t) (pk ct) (scratch : Store 540) :
    let raw := (selectedCodec S t).enc ((pk,ct),v)
    (selectedMatrixRows S t (List.finRange d)).run (banks ![raw,e.word,[],[]] scratch) 2 =
      colsW N K k d (simKeyMat (S := ringAt m n) v.Rm (inputBits v.attributeBits) v.W v.Ψ pk.Bj e.predicate) := by
  intro raw
  obtain ⟨_,h⟩ := selectedMatrixRows_run S t e v pk ct (List.finRange d) [] scratch
  rw [h]
  change [] ++ _ = _
  rw [List.nil_append,pack_rows]

private def queryPorts : Fin 2 ↪ Fin 4 := ⟨![3,1],by decide⟩

def decodeSelectedQuery (S layers : ℕ) : Tape.Prog 4 :=
  (Tape.Prog.map queryPorts (KeyFront.predicateProgram S layers)).seq ((cp 1 3).seq (clr 3))

theorem decodeSelectedQuery_run (raw w : List Bool) :
    (decodeSelectedQuery S n).run ![raw,w,[],[]] =
      ![raw,(RegisterExecution.decoded S n w).word,[],[]] := by
  let s : Store 4 := ![raw,w,[],[]]
  let dest : Store 2 := ![KeyFront.registerWord S n w,[]]
  have initial : s ∘ queryPorts = ![[],w] := by funext i; fin_cases i <;> rfl
  have out : Function.extend (queryPorts : Fin 2 → Fin 4) dest s 3 = dest 0 :=
    queryPorts.injective.extend_apply dest s 0
  have keep (j : Fin 4) (h : ∀ a, queryPorts a ≠ j) :
      Function.extend (queryPorts : Fin 2 → Fin 4) dest s j = s j := extend_apply_of_not_mem dest s h
  have k0 := keep 0 (by decide)
  have k2 := keep 2 (by decide)
  change (decodeSelectedQuery S n).run s = _
  simp only [decodeSelectedQuery,run_seq,run_map queryPorts.injective,initial,KeyFront.predicateProgram_run,run_copy,run_clear]
  change Function.update (Function.update (Function.extend _ dest s) 1 ((Function.extend _ dest s) 3)) 3 [] = _
  rw [out]
  funext j
  fin_cases j
  · exact k0
  · exact KeyFront.registerWord_eq ..
  · exact k2
  · rfl

noncomputable def queryMatrixProgram : Tape.Prog 544 :=
  (first 540 (decodeSelectedQuery S n)).seq (selectedMatrixRows S t (List.finRange d))

theorem queryMatrix_output (v : KeyWitness S t) (pk ct) (w : List Bool) (scratch : Store 540) :
    let raw := (selectedCodec S t).enc ((pk,ct),v)
    (queryMatrixProgram S t).run (banks ![raw,w,[],[]] scratch) 2 =
      colsW N K k d (simKeyMat (S := ringAt m n) v.Rm (inputBits v.attributeBits) v.W v.Ψ pk.Bj
        (RegisterExecution.decoded S n w).predicate) := by
  intro raw
  rw [queryMatrixProgram,run_seq,first_run,decodeSelectedQuery_run]
  exact selectedMatrix_output S t _ v pk ct scratch

theorem queryMatrix_key_answer (v : KeyWitness S t) (pk ct) (w : List Bool) (scratch : Store 540)
    (fits : w.length ≤ predicateBound S n) :
    let raw := (selectedCodec S t).enc ((pk,ct),v)
    let mat := (queryMatrixProgram S t).run (banks ![raw,w,[],[]] scratch) 2
    let pub := (publicCodec n (digit_capacity m) (config m (predicateBound S n))).enc pk
    let s := simTryStore N K k d pub.length (tryConfig m) pub mat
    ProgKey.keyTrySimCoinsP.law s = (v.rawAnswer pk w).map (Function.update s 0) := by
  dsimp only
  rw [queryMatrix_output]
  exact sampled_key_answer S t v pk w fits

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem queryMatrix_cert : (queryMatrixProgram S t).WF ∧ (queryMatrixProgram S t).CoinFree := by
  have step (i : Fin d) : (appendSelectedRow S t i).WF ∧ (appendSelectedRow S t i).CoinFree :=
    wf_coinFree_seq (second_cert _ ⟨setTapes_wf ..,setTapes_det ..⟩) (wf_coinFree_seq ⟨trivial,rfl⟩
      (wf_coinFree_seq ⟨trivial,rfl⟩ (wf_coinFree_seq (second_cert _ (selectedTrapdoorRow_cert ..))
        (wf_coinFree_seq ⟨trivial,rfl⟩ (first_cert _ ⟨Tape.Prog.wf_appendP ..,Tape.Prog.coinFree_appendP ..⟩)))))
  have rows (is : List (Fin d)) : (selectedMatrixRows S t is).WF ∧ (selectedMatrixRows S t is).CoinFree := by
    induction is with
    | nil => exact ⟨trivial,rfl⟩
    | cons i _ ih => exact wf_coinFree_seq (step i) ih
  have decoder : (KeyFront.predicateProgram S n).WF ∧ (KeyFront.predicateProgram S n).CoinFree :=
    KeyFront.predicateProgram_cert S n
  exact wf_coinFree_seq (first_cert _ (wf_coinFree_seq (wf_coinFree_map _ queryPorts.injective decoder)
    (wf_coinFree_seq ⟨trivial,rfl⟩ ⟨trivial,rfl⟩))) (rows _)

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
