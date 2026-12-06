import PE.Impl.RingBTVW.FamilyRegisterFlow
import PE.Impl.RingBTVW.FamilyTemplateDegree
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym SigabaNeo.Tape.ValVM
open SigabaNeo.Tape.Prog.StepT SigabaNeo.Tape.Prog.KST
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.WB2
open AdvancedEncryption.RingBTVW.Family.Register

namespace AdvancedEncryption.RingBTVW.Family.Register

def paramsTop (N K k d W Ic M x y th oB oW oP : ℕ) :=
  vTSn N K k d W Ic (wordsTx N K k d W th oB oW oP)
    (fun j => wfIn x y (eW j)) M

set_option maxHeartbeats 4000000
set_option maxRecDepth 150000
local macro "step_arithmetic" : tactic => `(tactic| (
  simp [qK,qN,qk,qd,pC,pV,pVG,mo',q,tmVars,pEval,mEval,lenA,VT,VG] <;> ring_nf <;> exact le_rfl))

theorem top_step_input (N K k d W Ic M x y th oB oW oP : ℕ) (j : Fin 132) :
    paramsTop N K k d W Ic M x y th oB oW oP (ms j) ≤ bsT N K k d j := by
  fin_cases j <;> try exact Nat.zero_le _
  case «3» =>
    change K ≤ pEval [0,N,K,k,d] (qK)
    step_arithmetic
  case «4» =>
    change N ≤ pEval [0,N,K,k,d] (qN)
    step_arithmetic
  case «5» =>
    change N*K ≤ pEval [0,N,K,k,d] (mo' 1 [1,1])
    step_arithmetic
  case «6» =>
    change 1 ≤ pEval [0,N,K,k,d] (pC 1)
    step_arithmetic
  case «7» =>
    change 2*k ≤ pEval [0,N,K,k,d] (mo' 2 [0,0,1])
    step_arithmetic
  case «8» =>
    change 2*k ≤ pEval [0,N,K,k,d] (mo' 2 [0,0,1])
    step_arithmetic
  case «9» =>
    change d*(2*k) ≤ pEval [0,N,K,k,d] (mo' 2 [0,0,1,1])
    step_arithmetic
  case «10» =>
    change 1 ≤ pEval [0,N,K,k,d] (pC 1)
    step_arithmetic
  case «11» =>
    change 1 ≤ pEval [0,N,K,k,d] (pC 1)
    step_arithmetic
  case «12» =>
    change d ≤ pEval [0,N,K,k,d] (qd)
    step_arithmetic
  case «13» =>
    change lenA N K k 1 ≤ pEval [0,N,K,k,d] (mo' 2 [1,1,1])
    step_arithmetic
  case «14» =>
    change lenA N K k d ≤ pEval [0,N,K,k,d] (mo' 2 [1,1,1,1])
    step_arithmetic
  case «15» =>
    change VT N K k d ≤ pEval [0,N,K,k,d] (pV)
    step_arithmetic
  case «16» =>
    change 1*(2*k)*N ≤ pEval [0,N,K,k,d] (mo' 2 [1,0,1])
    step_arithmetic
  case «17» =>
    change d*(2*k)*N ≤ pEval [0,N,K,k,d] (mo' 2 [1,0,1,1])
    step_arithmetic
  case «19» =>
    change pEval (tmVars M N K k (lenA N K k d)) (q 2 [1,1,1]) ≤ pEval [0,N,K,k,d] (mo' 2 [1,1,1])
    step_arithmetic
  case «20» =>
    change pEval (tmVars M N K k (lenA N K k d)) (q 1 [0,0,0,1]) ≤ pEval [0,N,K,k,d] (mo' 2 [1,1,1,1])
    step_arithmetic
  case «21» =>
    change pEval (tmVars M N K k (lenA N K k d)) (q 1 [1,1]) ≤ pEval [0,N,K,k,d] (mo' 1 [1,1])
    step_arithmetic
  case «86» =>
    change K ≤ pEval [0,N,K,k,d] (qK)
    step_arithmetic
  case «87» =>
    change 2*k*N ≤ pEval [0,N,K,k,d] (mo' 2 [1,0,1])
    step_arithmetic
  case «88» =>
    change k ≤ pEval [0,N,K,k,d] (qk)
    step_arithmetic
  case «89» =>
    change 2*k*(2*k*(N*K)) ≤ pEval [0,N,K,k,d] (mo' 4 [1,1,2])
    step_arithmetic

def paramsPred (N K k d W Ic M oP oR oX : ℕ) (B : Fin 120 → ℕ) :=
  vGSn N K k d W Ic (wordsG N K k d W oP oR oX) (encB (bsT N K k d) (VT N K k d) B) M

/-- The predicate template resets the additional step scratch cells that it uses. -/
theorem predicate_step_input (N K k d W Ic M oP oR oX : ℕ) (B : Fin 120 → ℕ) (j : Fin 132) :
    paramsPred N K k d W Ic M oP oR oX B (ms j) ≤ bsG N K k d j := by
  have inherited (i : Fin 132)
      (h : pLe (aGet σSt2 i.val) (aGet σStG2 i.val) = true) :
      bsT N K k d i ≤ bsG N K k d i := pEval_le_of_pLe _ h
  fin_cases j
  case «3» =>
    change K ≤ pEval [0,N,K,k,d] (qK)
    step_arithmetic
  case «4» =>
    change N ≤ pEval [0,N,K,k,d] (qN)
    step_arithmetic
  case «5» =>
    change N*K ≤ pEval [0,N,K,k,d] (mo' 1 [1,1])
    step_arithmetic
  case «6» =>
    change 2 ≤ pEval [0,N,K,k,d] (pC 2)
    step_arithmetic
  case «7» =>
    change 2*k ≤ pEval [0,N,K,k,d] (mo' 2 [0,0,1])
    step_arithmetic
  case «8» =>
    change 2*k ≤ pEval [0,N,K,k,d] (mo' 2 [0,0,1])
    step_arithmetic
  case «9» =>
    change d*(2*k) ≤ pEval [0,N,K,k,d] (mo' 2 [0,0,1,1])
    step_arithmetic
  case «10» =>
    change 1 ≤ pEval [0,N,K,k,d] (pC 1)
    step_arithmetic
  case «11» =>
    change 1 ≤ pEval [0,N,K,k,d] (pC 1)
    step_arithmetic
  case «12» =>
    change d ≤ pEval [0,N,K,k,d] (qd)
    step_arithmetic
  case «13» =>
    change lenA N K k 2 ≤ pEval [0,N,K,k,d] (mo' 4 [1,1,1])
    step_arithmetic
  case «14» =>
    change lenA N K k d ≤ pEval [0,N,K,k,d] (mo' 2 [1,1,1,1])
    step_arithmetic
  case «15» =>
    change VG N K k d ≤ pEval [0,N,K,k,d] pVG
    step_arithmetic
  case «16» =>
    change 2*(2*k)*N ≤ pEval [0,N,K,k,d] (mo' 4 [1,0,1])
    step_arithmetic
  case «17» =>
    change d*(2*k)*N ≤ pEval [0,N,K,k,d] (mo' 2 [1,0,1,1])
    step_arithmetic
  case «19» =>
    change pEval (tmVars M N K k (lenA N K k d)) (q 4 [1,1,1]) ≤ pEval [0,N,K,k,d] (mo' 4 [1,1,1])
    step_arithmetic
  case «20» =>
    change pEval (tmVars M N K k (lenA N K k d)) (q 1 [0,0,0,1]) ≤ pEval [0,N,K,k,d] (mo' 2 [1,1,1,1])
    step_arithmetic
  case «21» =>
    change pEval (tmVars M N K k (lenA N K k d)) (q 1 [1,1]) ≤ pEval [0,N,K,k,d] (mo' 1 [1,1])
    step_arithmetic
  case «86» =>
    change K ≤ pEval [0,N,K,k,d] (qK)
    step_arithmetic
  case «87» =>
    change 2*k*N ≤ pEval [0,N,K,k,d] (mo' 2 [1,0,1])
    step_arithmetic
  case «88» =>
    change k ≤ pEval [0,N,K,k,d] (qk)
    step_arithmetic
  case «89» =>
    change 2*k*(2*k*(N*K)) ≤ pEval [0,N,K,k,d] (mo' 4 [1,1,2])
    step_arithmetic
  case «90» =>
    change 2*k*(N*K) ≤ pEval [0,N,K,k,d] (mo' 2 [1,1,1])
    step_arithmetic
  case «91» =>
    change 2*k*(N*K) ≤ pEval [0,N,K,k,d] (mo' 2 [1,1,1])
    step_arithmetic
  case «93» =>
    change k*(2*k*(N*K)) ≤ pEval [0,N,K,k,d] (mo' 2 [1,1,2])
    step_arithmetic
  case «94» =>
    change k*(2*k*(N*K)) ≤ pEval [0,N,K,k,d] (mo' 2 [1,1,2])
    step_arithmetic
  case «92» => exact Nat.zero_le _
  all_goals apply inherited <;> decide +kernel

open AdvancedEncryption.RingBTVW.Family
open SigabaNeo.Lattices

private theorem grade_of_fn (f : Fin 120 → ℕ) (i : Fin 120) : gB (List.ofFn f) i = f i := by
  unfold gB
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  simp only [List.getElem_ofFn]

local macro "entry_degree" : tactic => `(tactic| (
  apply PolyCost.weaken
  · repeat' first
      | with_reducible assumption
      | with_reducible exact ringUpper
      | with_reducible exact widthUpper
      | with_reducible exact digitsUpper
      | with_reducible exact columnsUpper
      | with_reducible exact PolyCost.const _
      | with_reducible apply PolyCost.mul
      | with_reducible apply PolyCost.add
      | with_reducible apply PolyCost.sub
  · decide))

private theorem topWord12 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 12) = K+1 := rfl

private theorem topWord13 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 13) = K+2 := rfl

private theorem topWord14 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 14) = (K+1)*VT N K k d := rfl

private theorem topWord20 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 20) = K := rfl

private theorem topWord27 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 27) = 2 := rfl

private theorem topWord29 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 29) = 1 := rfl

private theorem topWord44 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 44) = th := rfl

private theorem topWord56 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 56) = 2*(K+1) := rfl

private theorem topWord59 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 59) = 2*(K+1)*N+1 := rfl

private theorem topWord92 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 92) = N := rfl

private theorem topWord93 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 93) = N-1 := rfl

private theorem count_register (W Ic : ℕ) (b : Fin 256 → ℕ) : ccVS W Ic b (mw GCNT) = Ic := by
  unfold ccVS
  change embedF (mkE capE capE_inj) _ _ ((mkE capE capE_inj) 0) = Ic
  rw [embedF_apply_self]
  change 0 + Ic = Ic
  exact Nat.zero_add _

private theorem template_count (N K k d W Ic M : ℕ) (b : Fin 256 → ℕ) :
    tmOutN N K k d M (tmplB tX0 (tmpl31 N K k d)
      ((cp (mw GS) (mw GSC)).lenBoundT ((clr (mw 12)).lenBoundT (ccVS W Ic b)))) (mw GCNT) = Ic := by
  unfold tmOutN
  rcases embedF_cases _ _ _ (mw GCNT) with ⟨_,e⟩ | ⟨j,e,_⟩
  · rw [e]
    exact count_register W Ic b
  · exact False.elim ((show ∀ j, tm31 j ≠ mw GCNT by decide) j e)

private theorem topWord102 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 102) = Ic :=
  template_count N K k d W Ic M _

private theorem topWord109 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 109) = nA := rfl

private theorem topWord113 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 113) = W := rfl

private theorem topWord117 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 117) = 2*(2*(K+1)) := rfl

private theorem topWord118 (N K k d W Ic M x y th oB oW oP : ℕ) :
    paramsTop N K k d W Ic M x y th oB oW oP (mw 118) = W-nA+1 := rfl

attribute [local irreducible] PolyCost in
theorem top_word_input (a : ℕ → Fin 256 → ℕ) (M x y th oB oW oP : ℕ → ℕ)
    (hh : PolyCost th 1)
    (hw : ∀ n i, a n i ≤ paramsTop (degree n) (modulusBits n) (digits n) (columns n) 512 (2^50) (M n) (x n) (y n) (th n) (oB n) (oW n) (oP n) i)
    (hbase : ∀ i, PolyCost (fun n => a n (mw i)) 22) (i : Fin 120) :
    PolyCost (fun n => a n (mw i)) (gB topEntry i) := by
  rw [topEntry,grade_of_fn]
  by_cases sparse : i.val ∈ [12, 13, 14, 20, 27, 29, 44, 56, 59, 92, 93, 102, 109, 113, 117, 118]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at sparse
    rcases sparse with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · obtain rfl : i = 12 := Fin.ext h
      apply PolyCost.mono (g := fun n => (modulusBits n)+1)
      · entry_degree
      · intro n; have h := hw n (mw 12); rw [topWord12] at h; exact h
    · obtain rfl : i = 13 := Fin.ext h
      apply PolyCost.mono (g := fun n => (modulusBits n)+2)
      · entry_degree
      · intro n; have h := hw n (mw 13); rw [topWord13] at h; exact h
    · obtain rfl : i = 14 := Fin.ext h
      apply PolyCost.mono (g := fun n => ((modulusBits n)+1)*VT (degree n) (modulusBits n) (digits n) (columns n))
      · simp only [VT,lenA]; entry_degree
      · intro n; have h := hw n (mw 14); rw [topWord14] at h; exact h
    · obtain rfl : i = 20 := Fin.ext h
      apply PolyCost.mono (g := fun n => (modulusBits n))
      · entry_degree
      · intro n; have h := hw n (mw 20); rw [topWord20] at h; exact h
    · obtain rfl : i = 27 := Fin.ext h
      apply PolyCost.mono (g := fun n => 2)
      · entry_degree
      · intro n; have h := hw n (mw 27); rw [topWord27] at h; exact h
    · obtain rfl : i = 29 := Fin.ext h
      apply PolyCost.mono (g := fun n => 1)
      · entry_degree
      · intro n; have h := hw n (mw 29); rw [topWord29] at h; exact h
    · obtain rfl : i = 44 := Fin.ext h
      apply PolyCost.mono (g := fun n => th n)
      · entry_degree
      · intro n; have h := hw n (mw 44); rw [topWord44] at h; exact h
    · obtain rfl : i = 56 := Fin.ext h
      apply PolyCost.mono (g := fun n => 2*((modulusBits n)+1))
      · entry_degree
      · intro n; have h := hw n (mw 56); rw [topWord56] at h; exact h
    · obtain rfl : i = 59 := Fin.ext h
      apply PolyCost.mono (g := fun n => 2*((modulusBits n)+1)*(degree n)+1)
      · entry_degree
      · intro n; have h := hw n (mw 59); rw [topWord59] at h; exact h
    · obtain rfl : i = 92 := Fin.ext h
      apply PolyCost.mono (g := fun n => (degree n))
      · entry_degree
      · intro n; have h := hw n (mw 92); rw [topWord92] at h; exact h
    · obtain rfl : i = 93 := Fin.ext h
      apply PolyCost.mono (g := fun n => (degree n)-1)
      · entry_degree
      · intro n; have h := hw n (mw 93); rw [topWord93] at h; exact h
    · obtain rfl : i = 102 := Fin.ext h
      apply PolyCost.mono (g := fun n => 2^50)
      · entry_degree
      · intro n; have h := hw n (mw 102); rw [topWord102] at h; exact h
    · obtain rfl : i = 109 := Fin.ext h
      apply PolyCost.mono (g := fun n => nA)
      · entry_degree
      · intro n; have h := hw n (mw 109); rw [topWord109] at h; exact h
    · obtain rfl : i = 113 := Fin.ext h
      apply PolyCost.mono (g := fun n => 512)
      · entry_degree
      · intro n; have h := hw n (mw 113); rw [topWord113] at h; exact h
    · obtain rfl : i = 117 := Fin.ext h
      apply PolyCost.mono (g := fun n => 2*(2*((modulusBits n)+1)))
      · entry_degree
      · intro n; have h := hw n (mw 117); rw [topWord117] at h; exact h
    · obtain rfl : i = 118 := Fin.ext h
      apply PolyCost.mono (g := fun n => 512-nA+1)
      · entry_degree
      · intro n; have h := hw n (mw 118); rw [topWord118] at h; exact h
  · have fallback : ∀ j : Fin 120, j.val ∉ [12, 13, 14, 20, 27, 29, 44, 56, 59, 92, 93, 102, 109, 113, 117, 118] → topWordDegree j = 22 := by decide +kernel
    rw [fallback i sparse]
    exact hbase i

private theorem predicateWord74 (N K k d W Ic M oP oR oX : ℕ) (B : Fin 120 → ℕ) :
    paramsPred N K k d W Ic M oP oR oX B (mw 74) = nPos N k := rfl

private theorem predicateWord102 (N K k d W Ic M oP oR oX : ℕ) (B : Fin 120 → ℕ) :
    paramsPred N K k d W Ic M oP oR oX B (mw 102) = Ic :=
  template_count N K k d W Ic M _

private theorem predicateWord109 (N K k d W Ic M oP oR oX : ℕ) (B : Fin 120 → ℕ) :
    paramsPred N K k d W Ic M oP oR oX B (mw 109) = nA := rfl

private theorem predicateWord113 (N K k d W Ic M oP oR oX : ℕ) (B : Fin 120 → ℕ) :
    paramsPred N K k d W Ic M oP oR oX B (mw 113) = W := rfl

private theorem predicateWord118 (N K k d W Ic M oP oR oX : ℕ) (B : Fin 120 → ℕ) :
    paramsPred N K k d W Ic M oP oR oX B (mw 118) = W-nA+1 := rfl

attribute [local irreducible] PolyCost in
theorem predicate_word_input (a : ℕ → Fin 256 → ℕ) (M oP oR oX : ℕ → ℕ)
    (B : ℕ → Fin 120 → ℕ)
    (hw : ∀ n i, a n i ≤ paramsPred (degree n) (modulusBits n) (digits n) (columns n) 512 (2^50) (M n) (oP n) (oR n) (oX n) (B n) i)
    (hbase : ∀ i, PolyCost (fun n => a n (mw i)) 22) (i : Fin 120) :
    PolyCost (fun n => a n (mw i)) (gB predicateEntry i) := by
  rw [predicateEntry,grade_of_fn]
  by_cases sparse : i.val ∈ [74, 102, 109, 113, 118]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at sparse
    rcases sparse with h|h|h|h|h
    · obtain rfl : i = 74 := Fin.ext h
      apply PolyCost.mono (g := fun n => nPos (degree n) (digits n))
      · simp only [nPos]; entry_degree
      · intro n; have h := hw n (mw 74); rw [predicateWord74] at h; exact h
    · obtain rfl : i = 102 := Fin.ext h
      apply PolyCost.mono (g := fun n => 2^50)
      · entry_degree
      · intro n; have h := hw n (mw 102); rw [predicateWord102] at h; exact h
    · obtain rfl : i = 109 := Fin.ext h
      apply PolyCost.mono (g := fun n => nA)
      · entry_degree
      · intro n; have h := hw n (mw 109); rw [predicateWord109] at h; exact h
    · obtain rfl : i = 113 := Fin.ext h
      apply PolyCost.mono (g := fun n => 512)
      · entry_degree
      · intro n; have h := hw n (mw 113); rw [predicateWord113] at h; exact h
    · obtain rfl : i = 118 := Fin.ext h
      apply PolyCost.mono (g := fun n => 512-nA+1)
      · entry_degree
      · intro n; have h := hw n (mw 118); rw [predicateWord118] at h; exact h
  · have fallback : ∀ j : Fin 120, j.val ∉ [74, 102, 109, 113, 118] → predicateWordDegree j = 22 := by decide +kernel
    rw [fallback i sparse]
    exact hbase i

theorem encB_of_components {a : Fin 256 → ℕ} {bs : Fin 132 → ℕ} {V : ℕ} {B : Fin 120 → ℕ}
    (hs : ∀ j, a (tS j) ≤ bs j) (hv : a tTV ≤ V) (hw : ∀ j, a (tWd j) ≤ B j)
    (hx : a tX0 = 0 ∧ a tX1 = 0 ∧ a tX2 = 0) : a ≤ encB bs V B := by
  intro t
  by_cases small : t.val < 132
  · let j : Fin 132 := ⟨t.val,small⟩
    have e : t = tS j := Fin.ext rfl
    rw [e,encB_tS]
    exact hs j
  by_cases tv : t.val = 132
  · rw [show t = tTV from Fin.ext tv,encB_tTV]
    exact hv
  by_cases word : t.val < 253
  · let j : Fin 120 := ⟨t.val-133,by omega⟩
    have e : t = tWd j := Fin.ext (by change t.val = 133+(t.val-133); omega)
    rw [e,encB_tWd]
    exact hw j
  rw [encB_hi _ _ _ t (by omega)]
  have tail : t = tX0 ∨ t = tX1 ∨ t = tX2 := by
    have := t.isLt
    rcases (show t.val = 253 ∨ t.val = 254 ∨ t.val = 255 by omega) with h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases tail with rfl|rfl|rfl <;> simp [hx.1,hx.2.1,hx.2.2]

theorem top_value_scratch (N K k d W Ic M x y th oB oW oP : ℕ) :
    let a := paramsTop N K k d W Ic M x y th oB oW oP
    a tTV = VT N K k d ∧ a tX0 = 0 ∧ a tX1 = 0 ∧ a tX2 = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem predicate_value_scratch (N K k d W Ic M oP oR oX : ℕ) (B : Fin 120 → ℕ) :
    let a := paramsPred N K k d W Ic M oP oR oX B
    a tTV = VG N K k d ∧ a tX0 = 0 ∧ a tX1 = 0 ∧ a tX2 = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

end AdvancedEncryption.RingBTVW.Family.Register
