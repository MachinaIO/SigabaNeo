import PE.ExpLUT.Practical.CircuitUniformSwitchSpecial

/-! Executable deterministic simulation of the actual finite table.
The project semantics uses a noncomputable unique-step specification.
These definitions instead iterate the stored actions, with proof that the
complete configuration and output agree at every clock. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
namespace Device
variable (d : Device) {x : List Bool}

def stepCode (c : Cfg d.tapes Bool (Fin d.states) x) :=
  match c.state with
  | none => c
  | some s => (d.action s c.inputSymbol c.workTapeSymbols).apply c

def execute (x : List Bool) (n : ℕ) :=
  d.stepCode^[n] (Cfg.init d.initial x)

theorem stepCode_eq (c : Cfg d.tapes Bool (Fin d.states) x) :
    d.stepCode c = d.model.step c := by
  unfold stepCode
  cases e : c.state with
  | none => rw [step_of_halt e]
  | some s => rw [step_of_state e,model,tr_ofTr]

theorem execute_eq (x : List Bool) (n : ℕ) :
    d.execute x n = d.model.runFrom (d.model.initCfg x) n := by
  rw [execute,runFrom,show @stepCode d x = d.model.step (input := x) from funext d.stepCode_eq]
  simp [model]

theorem executable (x : List Bool) (n : ℕ) :
    (d.machine n).run x = PMF.pure (d.execute x n).output := by
  rw [d.law,d.execute_eq]

theorem computes {n : ℕ} {y : List Bool} (v : (d.machine n).run x = PMF.pure y) :
    (d.execute x n).output = y := by
  rw [d.executable] at v
  simpa using congrArg PMF.support v

end Device

namespace Switch
def play (p : Code) (x : List Bool) := (chip p).execute x p.length
def eval (bits x : List Bool) := (play (scan bits.length bits) x).output
theorem replay (bits x : List Bool) :
    (load bits).run x = PMF.pure (eval bits x) := Device.executable _ _ _

theorem compiled_ok (B : Board) (n : ℕ) (x : List Bool) :
    eval (build (B,n)) x = (play (program B n) x).output := by
  unfold eval build
  rw [scan_ok (program B n) le_rfl]

theorem Accepts.complete {p : Code} {x y : List Bool} (v : Accepts p x y) :
    (play p x).state = none ∧ (play p x).output = y := by
  have u := v x 0 (Nat.zero_le _) rfl [] [] p.length le_rfl
  dsimp only at u
  rw [List.nil_append,List.append_nil] at u
  have e : (chip p).model.initCfg x = cfg p x 0 0 [] := by
    apply Cfg.ext
    · simp [Device.model,chip,q₀_ofTr,cfg,pc]
    · apply Fin.ext; simp [cfg,Wiring.mark]
    · exact funext fun i => Fin.elim0 i
    · exact funext fun i => Fin.elim0 i
    · rfl
  rw [play,Device.execute_eq,e]
  exact u

end Switch
namespace Public.Policy
variable {D : Public} {c : D.Certificate} (u : D.Policy c)

def image (n : ℕ) := Switch.build (u.panel,n)
def compute (n : ℕ) (j : StageId) := Switch.eval (u.image n) (u.request j)

theorem compute_eq (n : ℕ) (ht : D.p.tMax ≤ n) (hr : D.schedule.extra+D.schedule.retries ≤ n)
    (j : StageId) : u.compute n j = u.program j := by
  have v := (u.shared n ht hr j).build _ le_rfl
  rw [compute,image,Switch.compiled_ok]
  exact Device.computes _ v

theorem complete (n : ℕ) (ht : D.p.tMax ≤ n) (hr : D.schedule.extra+D.schedule.retries ≤ n)
    (j : StageId) :
    (Switch.play (Switch.program u.panel n) (u.request j)).state = none ∧
    u.compute n j = u.program j := by
  have v := Switch.valid u.panel (D.schedule.query j) ht hr (Wiring.pin_length u.contents _)
  exact ⟨v.complete.1,u.compute_eq n ht hr j⟩

end Public.Policy
end ExpLUTSaved.Uniform
