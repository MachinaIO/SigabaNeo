import PE.ExpLUT.Practical.CircuitUniformClosed

/-! Installing the public arithmetic blocks once leaves precisely the unary
capacity on the construction tape. The transition table and its exact
description length are independent of the capacity. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Switch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 300000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Wiring (Tick Script Field get getCode send right left mark mark_read)
variable {i j n r m t k u : ℕ} {x y z o : List Bool}

open Batch (Query Mode encMode)
open Portable (Shape encShape)
open Wiring (script count pins)
open FinitePE BlockSampler

namespace Builder
variable (A : Builder) (b : Board)

def prefixBits := Virtual.data encBoard b
def installed (n : ℕ) := A.device.staged (prefixBits b) A.c A.e n

theorem install_clock (n : ℕ) :
    (A.installed b n).time = 2*(A.c*((prefixBits b).length+n+1)^A.e) := rfl

theorem install_states (n : ℕ) :
    (A.installed b n).states = Virtual.states A.device.states (prefixBits b).length := rfl

theorem install_desc (n : ℕ) :
    let k := A.device.tapes
    let s := Virtual.states A.device.states (prefixBits b).length
    (A.installed b n).descLen = 6*s*3^k*(4+4*k+s.size) := by
  dsimp only
  rw [installed,Device.desc_eq,Virtual.staged,Virtual.description,Nat.card_fin]

theorem unary (n : ℕ) :
    (A.installed b n).run (encUnary n) = PMF.pure (build (b,n)) := by
  have e : (encSource (b,n)).length ≤ (prefixBits b).length+n := by
    rw [encSource,encPair_apply,List.length_append,encUnary_apply,List.length_replicate]
    exact le_rfl
  rw [installed,Device.staged,Device.specialize_run]
  exact A.run (b,n) _ e

theorem unary_load (n : ℕ) :
    PMF.map load ((A.installed b n).run (encUnary n)) = PMF.pure (generator b n) := by
  rw [unary,PMF.pure_map,load_ok]

theorem install_deterministic (n : ℕ) : (A.installed b n).Deterministic :=
  Device.deterministic _ _

theorem install_constant (n : ℕ) : (A.installed b n).descLen = (A.installed b 0).descLen :=
  (A.install_desc b n).trans (A.install_desc b 0).symm

theorem install_cost : PolyCost (fun i => (A.installed b i).cost) A.e := by
  have a : PolyCost (fun n => n) 1 := ⟨1,fun n => by simp⟩
  have l := ((PolyCost.const (prefixBits b).length).add a).add (PolyCost.const 1)
  have t := (PolyCost.const 2).mul ((PolyCost.const A.c).mul (l.pow A.e))
  apply ((t.add (PolyCost.const (A.installed b 0).descLen)).weaken (b := A.e) (by simp)).mono
  intro n
  rw [Machine.cost,A.install_clock,A.install_constant b n]

variable {B : ℕ → Board} {N : ℕ → ℕ} {g : ℕ}

theorem install_family (v : Growth B N g) :
    Virtual.Charges (fun i => A.installed (B i) (N i)) (6*g) A.e := by
  have a : PolyCost (fun i => (prefixBits (B i)).length) (6*g) := by
    apply v.input.mono
    intro i
    rw [source,encSource,encPair_apply,List.length_append]
    exact Nat.le_add_right _ _
  exact A.device.charges (Virtual.charges A.device.model A.c A.e a (v.limit.weaken (by omega)))

end Builder

open FinitePE BlockSampler
variable {p : Params} {J : KeyNet.InputData p} {f : Factors}
  (h : Fits p) (z : Initialized J.profile f)

theorem unary_controller (A : Builder) (k : ℕ) :
    let b := board h z k
    let G := A.installed b
    PolyCost (fun n => (G n).cost) A.e ∧ Virtual.Charges (generator b) 6 1 ∧
    PolyCost (fun n => (build (b,n)).length) 6 ∧
    ∀ n, (G n).Deterministic ∧ (G n).descLen = (G 0).descLen ∧
      (G n).run (encUnary n) = PMF.pure (build (b,n)) ∧
      load (build (b,n)) = generator b n ∧
      ∀ (t : ℕ) (a : Fits (Depth.atDepth p t)) (d : Calibrated.Request J k) (q : Query),
        t ≤ n → q.2.2 ≤ n →
        let x := command d t q
        let v := Calibrated.generate h z k (Calibrated.input t d q)
        ((G n).run (encUnary n)).bind (fun u => (load u).run x) = PMF.pure v ∧
        Tables.Result (fun _ => generator b n) x v (Calibrated.target a d q) := by
  refine ⟨A.install_cost _,fixed_cost _,(fixed_builder _ A).2.2.1,fun n =>
    ⟨A.install_deterministic _ _,A.install_constant _ _,A.unary _ _,load_ok _ _,?_⟩⟩
  intro t a d q ht hr
  have u := registers h z d a q ht hr
  refine ⟨?_,u⟩
  rw [A.unary,PMF.pure_bind,load_ok]
  exact u.build _ le_rfl

end ExpLUTSaved.Uniform.Switch
