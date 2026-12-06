import PE.Impl.ExpLUT.Asymptotic.EncAttributeBody

namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym
open AdvancedEncryption.ExpLUT.Prog.EncTight

def attributeWork := pAdd (pC 1) (pAdd (pMul (pC 16) (pAdd (work cinBody attributeRegisters) (pC 2))) (pC 1))

theorem attributes_layout (ρ : List ℕ) :
    TB cinP ρ σTE σTE ((2*top ρ+3)*pEval ρ attributeWork) := by
  have bs : Sound cinBody attributeRegisters attributeRegisters (work cinBody attributeRegisters) := by
    intro r k u hu l hi ht
    have h := block_layout attributeBodyRestores r k u hu l hi ht
    exact ⟨h.1,h.2.2⟩
  have loop := Sound.loop (39 : Fin 104) (show cinBody.NoGrow from rfl) bs
    (by decide +kernel : aLe attributeRegisters attributeRegisters = true) (σ := attributeRegisters) (fun _ _ => le_rfl)
  have cpOK : absPrim (Prim.copy (39 : Fin 104) 35) σTE = some attributeRegisters := by decide +kernel
  have all := Sound.seq (show (cp (39 : Fin 104) 35).NoGrow from rfl) (Sound.prim cpOK) loop
  intro k u hu l hi ht
  have h := all ρ k u hu l hi ht
  have out := lenBoundT_le_const _ ((show cinP.NoGrow from rfl).map u) ht
  refine ⟨fun j => ?_,out,h.2⟩
  by_cases hj : j = 39
  · subst j
    exact (out (u 39)).trans (pEval_of_isTop (by decide : isTop (aGet σTE 39) = true) ρ).ge
  · have b := h.1 j
    change _ ≤ bnd ρ (aSet σTE (39 : Fin 104).val (pC 16)) j at b
    simpa only [cinP,forN,bnd_aSet_apply,if_neg hj] using b

set_option maxHeartbeats 600000 in
attribute [local irreducible] PolyCost in
theorem attributes_degree {m : ℕ → ℕ} (hm : PolyCost m 6) :
    PolyCost (fun n => (2*m n+3)*pEval (inputs (m n) n) attributeWork) 18 := by
  have t := ((input_degrees hm).polyCost (work cinBody attributeRegisters)).weaken attributeBodySweeps
  simp only [attributeWork,pEval_pAdd,pEval_pMul,pEval_pC]
  exact (((PolyCost.const 2).mul hm).add (.const 3)).mul
    ((PolyCost.const 1).add (((PolyCost.const 16).mul (t.add (.const 2))).add (.const 1)))

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
