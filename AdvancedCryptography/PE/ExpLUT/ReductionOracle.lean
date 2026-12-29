import PE.ExpLUT.ReductionOracleAsm
import PE.ExpLUT.ReductionOracleSelChan
import PE.ExpLUT.ReductionOracleKeyChMain
import PE.ExpLUT.ReductionOracleChal
import PE.ExpLUT.ReductionOracleSelMidOk

/-!
# Part 1 of the reduction: the replaced oracle nodes

`OracleGoal` from the three channels: `chanOK_sel` (selection, from the middle `SelMid'`),
`chanOK_key` (key queries, from `KeyLaw`), `Chal.chanOKL_chal` (the challenge), assembled by
`oracle_step`.

`OracleGoal` assumes `1 ≤ C.L`: the own algorithm `chal` reads `r.q[0]`, out of bounds when `r.q`
is empty. The reduction's constants `consts` have `L = A.cost + 1`. `OracleGoalL` is the same
statement (`oracleGoal`).
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Dim

/-- `OracleGoal` for the constants with `1 ≤ C.L`. -/
def OracleGoalL (S : ℕ) (hS : 0 < S)
    (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) : Prop :=
  ∀ (C : Consts) (hC : C.S = S) (A : Implementation) (kA : ℕ) (a : Algorithm)
    (inst : Bridge.CInst C.D) (il : ℕ) (o : String) (ins outs : List (Ref × Size))
    (env : String → ℕ) (st : St C.κ) (s : Store),
    1 ≤ C.L → 1 ≤ C.κ → WideEnough C → Good C st → KeyLaw S hS keyW →
    (∀ rc ∈ ins.take 2, rc.2.eval kA env * widthAt A kA env rc.1 ≤ C.L) →
    (Node.run (rcircuit C A kA a) kA HB
        (handle C (opre A) o (ins.map fun (r, c) => (r.prefixed ap, c, wexp A r.buf))
          (outs.map fun (r, c) => (r.prefixed ap, c, wexp A r.buf))) env (encS C inst il st s)).run =
      ((Node.run A kA (HA (oracleR (specC S C.κ hS (keyW C.κ) (hC ▸ inst)))) (.oracle o ins outs)
          env s).run.run st).map fun q => q.1.map (encS C inst il q.2)

/-- **Part 1** (for `1 ≤ C.L`), from the middle of `sel`. -/
theorem oracleGoalL_of_selMid (S : ℕ) (hS : 0 < S)
    (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) (hM : SelMid') :
    OracleGoalL S hS keyW := by
  intro C hC A kA a inst il o ins outs env st s hL1 hκ hw hG hK hL
  refine oracle_step C hC (fun i => ?_) A kA a inst il o ins outs env st s hκ hw hG hK hL
  obtain ⟨i, hi⟩ := i
  obtain _ | _ | _ | i := i
  · exact chanOK_sel S hS keyW hM C hC
  · exact chanOK_key S hS keyW C hC
  · exact fun A kA a inst il env st s w =>
      Chal.chanOKL_chal S hS keyW C hC A kA a inst il env st s w hL1
  · omega

/-- **Part 1** (for `1 ≤ C.L`). -/
theorem oracleGoalL (S : ℕ) (hS : 0 < S)
    (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) :
    OracleGoalL S hS keyW :=
  oracleGoalL_of_selMid S hS keyW selMid_ok'

/-- **Part 1.** -/
theorem oracleGoal (S : ℕ) (hS : 0 < S)
    (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) :
    OracleGoal S hS keyW :=
  oracleGoalL S hS keyW

end AdvancedCryptography.ExpLUT.Red.Oracle

end
