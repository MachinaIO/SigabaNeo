import PE.ExpLUT.Practical.CircuitUniformAutoCost

/-! An executable interface for finite controllers. The transition
itself and the state numbering are ordinary data. Packing an instruction
never selects a successor from a proof of existence. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Virtual (Rule)
variable {k n m r : ℕ} {S : Type}

structure Device where
  tapes : ℕ
  states : ℕ
  initial : Fin states
  action : Rule tapes (Fin states)

namespace Device
variable (d : Device)
def model := ofTr d.initial d.action

def machine (n : ℕ) : Machine := ⟨d.tapes,d.states,{
  initial := d.initial
  tr := fun s i w _ _ => .step (d.action s i w) (fun _ => none) (fun _ => 0)
  },n⟩

theorem deterministic (n : ℕ) : (d.machine n).Deterministic := fun _ _ _ _ => rfl

theorem normalize (tm : MultiTapeTM k Bool S) :
    ofTr tm.q₀ tm.tr = tm := by
  have q : (fun s i w a => tm.tr s i w = a) = tm.Tr := by
    funext s i w a
    exact propext tr_iff.symm
  cases tm with
  | mk M det =>
    cases M
    unfold ofTr
    congr 2

theorem law (n : ℕ) (x : List Bool) :
    (d.machine n).run x = PMF.pure (d.model.runFrom (d.model.initCfg x) n).output := by
  have eq : (d.machine n).machine =
      (MultiTapePTM.ofDeterministic (Oracle := Fin 0) d.model) := by
    unfold machine MultiTapePTM.ofDeterministic model
    simp only [q₀_ofTr,tr_ofTr]
  have h := MultiTapePTM.run_interpret_ofDeterministic (Oracle := Fin 0) d.model
    (ProbComp.uniform Bool) (fun o => o.elim0)
    (fun q (s : Unit) => (fun a => (a, s)) <$> ProbComp.unifOracle q)
    (Probability.PMF.uniformOfFintype Bool)
    (fun s => by
      rw [OracleComp.run_interpret_stateless]
      exact congrArg (PMF.map (fun bit => (bit, s))) (ProbComp.eval_uniform Bool)) n
    ((MultiTapePTM.ofDeterministic (Oracle := Fin 0) d.model).initialConfig x) ()
  rw [OracleComp.run_interpret_stateless] at h
  have hout := congrArg (PMF.map Prod.fst) h
  rw [PMF.monad_map_eq_map, PMF.map_comp, PMF.pure_map] at hout
  change PMF.map id _ = _ at hout
  rw [PMF.map_id] at hout
  unfold Machine.run
  rw [eq]
  exact hout

theorem ofTM (n : ℕ) (x : List Bool) :
    (d.machine n).run x = (Machine.ofTM d.model n).run x := by
  rw [Machine.run_ofTM,law]

def pack (e : S ≃ Fin n) (q : S) (δ : Rule k S) : Device where
  tapes := k
  states := n
  initial := e q
  action s i w :=
    let a := δ (e.symm s) i w
    {a with state := a.state.map e}

theorem pack_model (e : S ≃ Fin n) (q : S) (δ : Rule k S) :
    (pack e q δ).model = (ofTr q δ).relabel e := by
  unfold model pack relabel
  simp only [q₀_ofTr,tr_ofTr]

theorem pack_run [Finite S] (e : S ≃ Fin n) (q : S) (δ : Rule k S) (r : ℕ) (x : List Bool) :
    ((pack e q δ).machine r).run x = (Machine.ofTM (ofTr q δ) r).run x := by
  rw [law,Machine.run_ofTM,pack_model]
  exact congrArg (fun c => PMF.pure c.output)
    (runFrom_relabel (ofTr q δ) e ((ofTr q δ).initCfg x) r)

end Device
end ExpLUTSaved.Uniform
