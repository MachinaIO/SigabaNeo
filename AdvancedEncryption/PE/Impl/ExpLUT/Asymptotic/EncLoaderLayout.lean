import PE.Impl.ExpLUT.Asymptotic.EncRowDegree

/-! Per-tape bounds established by the public loader on the normalized core store. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym
open SigabaNeo.Tape.Prog.SpecT SigabaNeo.Lattices.Algo.NegaG
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.EncW
open AdvancedEncryption.ExpLUT.Prog.EncTight
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

private abbrev helperInput := openSlots σHE 5 6
private abbrev autInput := openSlots σAE 7 8

local macro "loader_slot" : tactic => `(tactic| first
  | (simpa [inputs,bnd,σTE,helperInput,autInput,openSlots,aSet,σHE,σAE,aGet,pTop,pEval,mEval] using min_le_left _ _)
  | (apply le_trans (min_le_right _ _)
     simp only [encInitOps,publicInitOps,coinInitOps,templateInitOps,finRange8,zeroInit,
       List.map_cons,List.map_nil,List.cons_append,List.nil_append,initB,List.length_replicate,
       length_wd, rotationLength_eq]
     norm_num [inputs,bnd,σTE,helperInput,autInput,openSlots,aSet,σHE,σAE,aGet,pTop,pNK,pN,pK,mo,pm,pn,pC,pEval,mEval,bSlot,
       helperSlot,autSlot,tailSlot,phaseSlot,Function.update,BCol,Wb,len_sum,len_fin]
     all_goals first | ring_nf; omega | omega))

theorem helperBox (n M : ℕ) (v : Fin 321 → ℕ) (i : Fin 69) :
    min M (initB (encInitOps (dims n)) v (helperSlot i)) ≤ bnd (inputs M n) helperInput i := by
  by_cases h : i.val < 16
  · obtain ⟨j,hj⟩ : ∃ j : Fin 16, i = Fin.castLE (by decide : 16 ≤ 69) j := ⟨⟨i.val,h⟩,rfl⟩
    subst i
    fin_cases j <;> loader_slot
  · have tail : ∀ j : Fin 69, 16 ≤ j.val → aGet helperInput j.val = pTop := by decide +kernel
    simp only [bnd,tail i (by omega)]
    simpa [inputs,pEval,mEval,pTop] using min_le_left M _

theorem automorphismBox (n M : ℕ) (v : Fin 321 → ℕ) (i : Fin 85) :
    min M (initB (encInitOps (dims n)) v (autSlot i)) ≤ bnd (inputs M n) autInput i := by
  by_cases h : i.val < 20
  · obtain ⟨j,hj⟩ : ∃ j : Fin 20, i = Fin.castLE (by decide : 20 ≤ 85) j := ⟨⟨i.val,h⟩,rfl⟩
    subst i
    fin_cases j <;> loader_slot
  · have tail : ∀ j : Fin 85, 20 ≤ j.val → aGet autInput j.val = pTop := by decide +kernel
    simp only [bnd,tail i (by omega)]
    simpa [inputs,pEval,mEval,pTop] using min_le_left M _

theorem tailBox (n M : ℕ) (v : Fin 321 → ℕ) (i : Fin 104) :
    min M (initB (encInitOps (dims n)) v (tailSlot i)) ≤ bnd (inputs M n) σTE i := by
  by_cases h : i.val < 39
  · obtain ⟨j,hj⟩ : ∃ j : Fin 39, i = Fin.castLE (by decide : 39 ≤ 104) j := ⟨⟨i.val,h⟩,rfl⟩
    subst i
    fin_cases j <;> loader_slot
  · have tail : ∀ j : Fin 104, 39 ≤ j.val → aGet σTE j.val = pTop := by decide +kernel
    simp only [bnd,tail i (by omega)]
    simpa [inputs,pEval,mEval,pTop] using min_le_left M _

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
