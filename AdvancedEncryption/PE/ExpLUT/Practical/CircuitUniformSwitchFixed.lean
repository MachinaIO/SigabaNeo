import PE.ExpLUT.Practical.CircuitUniformSwitchDeploy

/-! For a fixed arithmetic layout the clock and the entire controller
description have degrees six and twelve in the unary capacity. The
generated file has degree four, including all addresses. -/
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

local notation "cn" => PolyCost.const
variable (b : Board)
theorem fixed_words : PolyCost (words b) 4 := by
  have a : PolyCost (fun n => n) 1 := ⟨1,fun n => by simp⟩
  have c := cn ((encShape b.1).length+capacityBits b)
  have u := ((a.add a).add (cn 1)).mul ((c.add a).add (cn 1))
  exact (cn 24000).mul (u.pow 2)

theorem fixed_bill : PolyCost (bill b) 6 := by
  have a : PolyCost (fun n => n) 1 := ⟨1,fun n => by simp⟩
  have f := (fixed_words b).mul (cn (2*capacityBits b+1))
  have q := a.add (cn 1)
  have l := (q.mul ((q.mul (f.add (cn 2))).add (cn 2))).add (cn 1)
  exact ((cn 16).mul l).add (cn 15)

theorem fixed_cost : Virtual.Charges (generator b) 6 1 := by
  have t := (fixed_bill b).mono (clock b)
  have s : PolyCost (fun i => (generator b i).states) 6 := t.add (cn 1)
  have p : PolyCost (fun i => (generator b i).descLen) 12 := by
    apply (((cn 6).mul s).mul ((cn 4).add s)).mono
    intro i
    rw [description]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.size_le_self _) _)
  exact ⟨fun _ => Device.deterministic _ _,s,p,t,t.add p⟩

theorem fixed_builder (A : Builder) :
    let w := fun n => encSource (b,n)
    PolyCost (fun n => (w n).length) 1 ∧
    PolyCost (fun n => (builderAt b n A).cost) A.e ∧
    PolyCost (fun n => (build (b,n)).length) 6 ∧
    ∀ n, PMF.map load ((builderAt b n A).run (w n)) = PMF.pure (generator b n) := by
  have a : PolyCost (fun n => n) 1 := ⟨1,fun n => by simp⟩
  have s : PolyCost (fun n => (encSource (b,n)).length) 1 := by
    simp only [encSource,length_encPair,encUnary_apply,List.length_replicate]
    exact (cn _).add a
  have d := A.cost s
  rw [one_mul] at d
  exact ⟨s,d,((cn 43).mul (fixed_bill b)).mono fun i =>
    (short _ _).trans (Nat.mul_le_mul_left _ (program_bound _ _)),A.produces b⟩

variable {p : Params} {J : KeyNet.InputData p} {f : Factors}
  (h : Fits p) (z : Initialized J.profile f)

theorem fixed_programs (D : ℕ → Calibrated.Request J k) (T : ℕ → ℕ) (Q : ℕ → Query)
    (v : ∀ n, T n ≤ n) (r : ∀ n, (Q n).2.2 ≤ n) :
    Assembler.Budget (fun n => Calibrated.generate h z k (Calibrated.input (T n) (D n) (Q n))) 4 := by
  apply Assembler.poly
  apply (fixed_words (board h z k)).mono
  intro n
  have u := words_le (board h z k) (Q n) (v n) (r n) (Wiring.pin_length (D n) (Q n))
  have e : Wiring.generate (board h z k).1 (Q n) (T n) (pins (D n) (Q n)) =
      Portable.applyShape (Portable.shape h z k) (Calibrated.input (T n) (D n) (Q n)) :=
    Wiring.agreement _ (Calibrated.input (T n) (D n) (Q n))
  rwa [e,Portable.shape_eq] at u

end ExpLUTSaved.Uniform.Switch
