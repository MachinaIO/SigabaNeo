import PE.ExpLUT.Practical.CircuitUniformSwitchRun

/-! The closed controller takes public root values, table coefficients
and both schedulers on tape for the KeyGen branch. Setup and Enc just
read the selected factor bank. Dec only needs the public depth. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Switch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Wiring (Tick Script Field get getCode send right left mark mark_read)
variable {i j n r m t k u : ℕ} {x y z o : List Bool}

open Batch (Query Mode encMode)
open Portable (Shape encShape)
open Wiring (script count pins)
open FinitePE BlockSampler

variable {p : Params} {J : KeyNet.InputData p} {f : Factors}
  (h : Fits p) (b : Initialized J.profile f) (d : Calibrated.Request J k)

theorem same_controller (n k : ℕ) :
    let M := generator (board h b k) n
    M.Deterministic ∧ M.time ≤ bill (board h b k) n ∧ M.states = M.time+1 ∧
    M.cost = M.time+6*M.states*(4+M.states.size) ∧
    ∀ (t : ℕ) (a : Fits (Depth.atDepth p t)) (d : Calibrated.Request J k) (q : Query),
      t ≤ n → q.2.2 ≤ n →
      Tables.Result (fun _ => M) (command d t q)
        (Calibrated.generate h b k (Calibrated.input t d q)) (Calibrated.target a d q) :=
  ⟨Device.deterministic _ _,clock _ _,states _ _,cost _ _,
    fun _ a d q ht hr => registers h b d a q ht hr⟩

end ExpLUTSaved.Uniform.Switch
namespace ExpLUTSaved.Uniform.Public.Policy
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

variable {D : Public} {c : D.Certificate} (u : D.Policy c)

def panel := Switch.board c.fits u.valid D.fieldWidth
def controller (n : ℕ) := Switch.generator u.panel n
def request (j : StageId) := Switch.command u.contents D.p.tMax (D.schedule.query j)

theorem request_size (j : StageId) :
    (u.request j).length = D.p.tMax+(D.schedule.extra+D.schedule.retries)+(u.pins j).length+6 :=
  Switch.word_size _

theorem on_tape (j : StageId) :
    Tables.Result u.controller (u.request j) (u.program j) (select (D.target c) j) := by
  rw [←u.represents]
  exact Switch.capacity (t := D.p.tMax) c.fits u.valid u.contents c.fits _

theorem shared (n : ℕ) (dt : D.p.tMax ≤ n) (rt : D.schedule.extra+D.schedule.retries ≤ n) :
    ∀ j, Tables.Result (fun _ => u.controller n) (u.request j)
      (u.program j) (select (D.target c) j) := by
  intro j
  rw [←u.represents]
  exact Switch.registers c.fits u.valid u.contents c.fits _ dt rt

theorem build (A : Switch.Builder) (n : ℕ) (dt : D.p.tMax ≤ n)
    (rt : D.schedule.extra+D.schedule.retries ≤ n) :
    let B := Switch.builderAt u.panel n A
    let a := B.run (Switch.encSource (u.panel,n))
    PMF.map Switch.load a = PMF.pure (u.controller n) ∧
    ∀ j, a.bind (fun t => (Switch.load t).run (u.request j)) = PMF.pure (u.program j) ∧
      Tables.Result (fun _ => u.controller n) (u.request j) (u.program j) (select (D.target c) j) := by
  refine ⟨A.produces _ _,fun j => ⟨?_,u.shared n dt rt j⟩⟩
  rw [Switch.compiled]
  exact (u.shared n dt rt j).build _ le_rfl

end ExpLUTSaved.Uniform.Public.Policy
