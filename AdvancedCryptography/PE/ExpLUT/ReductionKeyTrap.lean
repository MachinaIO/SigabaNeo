import PE.ExpLUT.ReductionKeyTrapBody
import PE.ExpLUT.ReductionKeyTrapFinish

/-!
# The box rejection of the key channel

The random prefix supplies the proposal. The remaining nodes compute the simulated shift, test
the result in the small box, mask the key on rejection and write the answer word.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle


open Samplers

variable {C : Consts} {σ : Registers C.D} {F : String → List ℕ}
  {m : MPKt C.D C.κ} {Fb : BP (Pos C.κ)} {Rh : SimMat (Wb C.D) (Jh C.D) (setting C.D)}

theorem keyTryR_eq (S κ : ℕ) (m : MPKt (dims S κ) κ) (Fb : BP (Pos κ))
    (Rh : SimMat (Wb (dims S κ)) (Jh (dims S κ)) (setting (dims S κ)))
    (p : PI (dims S κ) → Rg (dims S κ)) :
    keyTryR S κ m Fb Rh p =
      if shifted (dims S κ) m Fb Rh p ∈ Small S κ then
        some (shifted (dims S κ) m Fb Rh p, targetZ (dims S κ) m Fb p)
      else none := by
  unfold keyTryR shifted targetZ Samplers.dec decK
  rfl

theorem restRun (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store) (env : String → ℕ)
    (hκ : 1 ≤ C.κ) (hF : KFits C F) (hr : KRep C F σ) (h : Ready C.D σ m Fb Rh)
    (ha : F "r.ans" = List.replicate C.Lans 0) (p : PI C.D → Rg C.D) :
    KEx C A kA a s ((decompose C ++ shift C) ++ finish C) env (sampled C F p) fun G ↦
      KFits C G ∧ (∀ y ∉ trapNames, G y = F y) ∧
      G "r.ans" = fit C.Lans (bitsToNats (skWord C.D m
        (keyOfOutput (keyTryR C.S C.κ m Fb Rh p)))) := by
  rw [keyTryR_eq]
  obtain ⟨G, τ, e, hG, r, hm, hk, ha', he⟩ := middleRun A kA a s env hF hr h ha p
  obtain ⟨G', e', hG', he', hans⟩ := finishRun A kA a s env hκ hG r hm hk ha'
  refine ⟨G', ?_, hG', fun y hy ↦ (he' y hy).trans (he y hy), hans⟩
  rw [Node.runAll_append, e, pure_bind, e']

end AdvancedCryptography.ExpLUT.Red.Key.Trap

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Samplers Oracle Trap Dim

/-- One simulated rejection try on the key circuit, including its coins and the answer buffer. -/
theorem trapSpec : TrapSpec := by
  intro C A kA a s env F σ m Fb Rh hκ hF hr hm hg ha hv hk h2 ht htg h0 hans
  have h : Ready C.D σ m Fb Rh := ⟨hm, hg, ha, hv, h2, ht, htg, h0⟩
  let p := proposal C.S C.κ (boxBits C.S C.κ)
  have rest := fun cs ↦ restRun A kA a s env hκ hF hr h hans (p cs)
  unfold KEx at rest
  choose G e hG using rest
  refine ⟨G, ?_, hG⟩
  rw [trapSeg_eq, List.append_assoc (draws C) (decompose C) (shift C),
    List.append_assoc (draws C), Node.runAll_append]
  exact run_bind_map (coins (keyCoins C.S C.κ))
    (fun cs ↦ Eg C (sampled C F (p cs)) ++ s.prefixed ap)
    (fun cs ↦ Eg C (G cs) ++ s.prefixed ap) _ _ (drawsRun A kA a s env hr hk) e

end AdvancedCryptography.ExpLUT.Red.Key

end
