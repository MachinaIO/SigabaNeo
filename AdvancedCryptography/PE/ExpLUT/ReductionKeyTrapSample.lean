import PE.ExpLUT.ReductionKeyTrapLayout
import PE.ExpLUT.ReductionOracleSelMidCoins
import PE.ExpLUT.RunKeyGenB

/-!
# Executing the perturbation sampler

One call of the Gaussian sampler writes the whole key buffer from one tape. The buffer then
holds the perturbation `KGB.pB` of `keyGen`, on all the columns of the key.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle
open SigabaNeo.Lattices.Trapdoor.MP12


open Samplers

variable {C : Consts} {σ : Registers C.D} {F : String → List ℕ} {env : String → ℕ}

/-- Write a complete key buffer. -/
def putKey (C : Consts) (F : String → List ℕ) (f : ℕ → Rg C.D) :=
  Function.update F KB.key.name (rlist C.D.N C.D.K (KC C.D) f)

/-- The contents after the draw of the perturbation `p`. -/
def sampled (C : Consts) (F : String → List ℕ) (p : Keyt C.D) :=
  putKey C F (keyF C.D p)

/-- The number of coins of one key query. -/
abbrev tapeLen (C : Consts) : ℕ := nKey C.D * C.D.N * Dyadic.tapeBits (MP12.level C.S C.κ)

variable (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)

theorem drawRun (env : String → ℕ) (hr : KRep C F σ) :
    (Node.run (rcircuit C A kA a) kA HB (draw C) env (Eg C F ++ s.prefixed ap)).run =
      (SigabaNeo.CoinBlocks.coins (tapeLen C)).map fun cs ↦
        some (Eg C (sampled C F (KGB.pB C.D (MP12.level C.S C.κ) cs)) ++ s.prefixed ap) := by
  have hp : ([oc C "KC", oc C "N", oc C "K", levelSize C] : List Size).map (·.eval kA env) =
      [KC C.D, C.D.N, C.D.K, MP12.level C.S C.κ] := by
    simp only [List.map_cons, List.map_nil, oc, Size.eval, oe_N, oe_K, oe_KC, oenv_u_eq,
      MP12.level]
  unfold draw
  rw [k_samp (A := A) (kA := kA) (a := a) (s := s) (bo := .key) (oo := 0) (n := KC C.D)
    (g := gaussianRing C.D.N C.D.K (MP12.level C.S C.κ)) hr rfl rfl rfl
    (fun cs ↦ by rw [hp]; exact congrArg (fun l ↦ [l]) (sampleCoefs_eq _ _ _ _ _ cs))
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.zero_mul, Nat.add_zero])
    (Nat.zero_add _).le, hp, run_HB_coins_bind]
  refine congrArg (fun f ↦ PMF.bind _ f) (funext fun cs ↦ ?_)
  refine congrArg (fun G ↦ PMF.pure (some (Eg C G ++ s.prefixed ap))) ?_
  refine congrArg (Function.update F KB.key.name) (rlist_congr fun r hr ↦ ?_)
  have hr' : r < KC C.D := hr
  rw [upd_all _ _ _ hr']
  exact (KGB.keyF_pB C.D _ cs hr).symm

end AdvancedCryptography.ExpLUT.Red.Key.Trap
