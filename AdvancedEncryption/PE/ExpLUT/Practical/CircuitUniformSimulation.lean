import PE.ExpLUT.Practical.CircuitUniformPrefixMachine
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Virtual
open Turing.MultiTapeTM
variable {S : Type} {k n d : ℕ}
variable (p : List Bool) {x : List Bool}

theorem correction (c : Cfg k Bool S (p++x)) (a : Action k Bool S) :
    let i := view p c.inputPos
    let u := first p i a.inputTape
    let mid := (beginTick p i a).apply (project p c)
    (finishTick p a.state u.1 u.2.2 mid.inputSymbol).apply mid = project p (a.apply c) := by
  have z := walk p c.inputPos a.inputTape
  dsimp only at z ⊢
  rw [read]
  apply Cfg.ext
  · simp only [finishTick,project,beginTick,Action.apply,z.1]
  · exact z.2
  · rfl
  · simp [finishTick,project,beginTick,Action.apply]
  · simp [finishTick,project,beginTick,Action.apply]

variable (tm : MultiTapeTM k Bool S)
theorem advance (c : Cfg k Bool S (p++x)) :
    (install p tm).step ((install p tm).step (project p c)) = project p (tm.step c) := by
  cases e : c.state with
  | none =>
    have z : (project p c).state = none := by simp [project,e]
    rw [step_of_halt e,step_of_halt z,step_of_halt z]
  | some q =>
    have z : (project p c).state = some (.inl (q,view p c.inputPos)) := by simp [project,e]
    rw [step_of_state e,step_of_state z]
    simp only [install,build,tr_ofTr,transition,peek_project]
    have same : (project p c).workTapeSymbols = c.workTapeSymbols := rfl
    rw [same]
    let a := tm.tr q c.inputSymbol c.workTapeSymbols
    let j := view p c.inputPos
    let u := first p j a.inputTape
    let y := (beginTick p j a).apply (project p c)
    have h : y.state = some (.inr (a.state,u.1,u.2.2)) := rfl
    rw [step_of_state h,tr_ofTr]
    exact correction p c a

theorem exact_run (n : ℕ) (x : List Bool) :
    (install p tm).runFrom ((install p tm).initCfg x) (2*n) =
      project p (tm.runFrom (tm.initCfg (p++x)) n) := by
  rw [start]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runFrom,Nat.mul_succ,Function.iterate_succ_apply'] at ih ⊢
    rw [ih,advance]

noncomputable def machine [Finite S] (n : ℕ) : Machine := Machine.ofTM (install p tm) (2*n)

theorem law [Finite S] (n : ℕ) (x : List Bool) :
    (machine p tm n).run x = (Machine.ofTM tm n).run (p++x) := by
  rw [machine,Machine.run_ofTM,Machine.run_ofTM,exact_run]
  rfl

end Virtual
end ExpLUTSaved.Uniform
