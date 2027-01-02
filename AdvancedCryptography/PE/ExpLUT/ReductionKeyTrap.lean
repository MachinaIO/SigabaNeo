import PE.ExpLUT.ReductionKeyTrapBody
import PE.ExpLUT.ReductionKeyTrapFinish

/-!
# The Gaussian preimage of the key channel

The random prefix supplies the perturbation. The remaining nodes compute the open syndrome, its
gadget digits and the correction by the simulated trapdoor, and write the answer word.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle


open Samplers

variable {C : Consts} {σ : Registers C.D} {F : String → List ℕ}
  {m : MPKt C.D C.κ} {Fb : BP (Pos C.κ)} {Rh : SimMat (Wb C.D) (Jh C.D) (setting C.D)}

theorem restRun (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store) (env : String → ℕ)
    (hκ : 1 ≤ C.κ) (hF : KFits C F) (hr : KRep C F σ) (h : Ready C.D σ m Fb Rh)
    (ha : F "r.ans" = List.replicate C.Lans 0) (p : Keyt C.D) :
    KEx C A kA a s ((decompose C ++ shift C) ++ finish C) env (sampled C F p) fun G ↦
      KFits C G ∧ (∀ y ∉ trapNames, G y = F y) ∧
      G "r.ans" = fit C.Lans (bitsToNats (skWord C.D m (finished C.D m Fb Rh p))) := by
  obtain ⟨G, τ, e, hG, r, hm, hk, ha', he⟩ := middleRun A kA a s env hF hr h ha p
  obtain ⟨G', e', hG', he', hans⟩ := wordRun A kA a s env hκ hG r hm hk ha'
  refine ⟨G', ?_, hG', fun y hy ↦ (he' y hy).trans (he y hy), hans⟩
  rw [Node.runAll_append, e, pure_bind, e']

end AdvancedCryptography.ExpLUT.Red.Key.Trap

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Samplers Oracle Trap Dim

/-- One simulated preimage on the key circuit, including its coins and the answer buffer. -/
theorem trapSpec : TrapSpec := by
  intro C A kA a s env F σ m Fb Rh hκ hF hr hm hg ha hv ht htg h0 hans
  have h : Ready C.D σ m Fb Rh := ⟨hm, hg, ha, hv, ht, htg, h0⟩
  let p := Arch.KGB.pB C.D (MP12.level C.S C.κ)
  have rest := fun cs ↦ restRun A kA a s env hκ hF hr h hans (p cs)
  unfold KEx at rest
  choose G e hG using rest
  refine ⟨G, ?_, hG⟩
  rw [trapSeg_eq, Node.runAll_cons]
  exact run_bind_map (SigabaNeo.CoinBlocks.coins (tapeLen C))
    (fun cs ↦ Eg C (sampled C F (p cs)) ++ s.prefixed ap)
    (fun cs ↦ Eg C (G cs) ++ s.prefixed ap) _ _ (drawRun A kA a s env hr) e

end AdvancedCryptography.ExpLUT.Red.Key

end
