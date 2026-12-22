import PE.ExpLUT.Practical.CircuitUniformSwitchCost

/-! The controller compiler and the resulting controller are charged
separately. The size bounds do not depend on a clock witness. -/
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

variable {B : ℕ → Board} {N : ℕ → ℕ} {g : ℕ}
local notation "cn" => PolyCost.const

structure Growth (B : ℕ → Board) (N : ℕ → ℕ) (g : ℕ) : Prop where
  blocks : PolyCost (fun i => (encShape (B i).1).length) (6*g)
  registers : PolyCost (fun i => (B i).2) g
  limit : PolyCost N g

def source (B : ℕ → Board) (N : ℕ → ℕ) (i : ℕ) := encSource (B i,N i)
def output (B : ℕ → Board) (N : ℕ → ℕ) (i : ℕ) := build (B i,N i)
def family (B : ℕ → Board) (N : ℕ → ℕ) (i : ℕ) := generator (B i) (N i)

theorem description (b : Board) (n : ℕ) :
    (generator b n).descLen = 6*(generator b n).states*(4+(generator b n).states.size) := by
  rw [Machine.descLen]
  change 6 * _ * 3^0 * 3^0 * Machine.entryBits 0 _ 0 = _
  simp [Machine.entryBits]

namespace Growth
variable (v : Growth B N g)
include v

theorem input : PolyCost (fun i => (source B N i).length) (6*g) := by
  simp only [source,encSource,encBoard,length_encPair,encUnary_apply,List.length_replicate]
  have a := ((((cn 2).mul v.blocks).add (cn 1)).add v.registers)
  exact ((((cn 2).mul a).add (cn 1)).add v.limit).weaken (by simp; omega)

theorem charge : PolyCost (fun i => bill (B i) (N i)) (17*g) := by
  have c := v.registers.add (cn (70*64))
  have q := v.limit.add (cn 1)
  have a := ((v.limit.add v.limit).add (cn 1)).mul
    (((v.blocks.add c).add v.limit).add (cn 1))
  have f := ((cn 24000).mul (a.pow 2)).mul (((cn 2).mul c).add (cn 1))
  have l := (q.mul ((q.mul (f.add (cn 2))).add (cn 2))).add (cn 1)
  exact (((cn 16).mul l).add (cn 15)).weaken (by simp; omega)

theorem resources : Virtual.Charges (family B N) (17*g) 1 := by
  have t : PolyCost (fun i => (family B N i).time) (17*g) :=
    v.charge.mono fun i => clock _ _
  have s : PolyCost (fun i => (family B N i).states) (17*g) :=
    ((t.add (cn 1)).weaken (by simp)).mono fun i => (states _ _).le
  have p : PolyCost (fun i => (family B N i).descLen) (2*(17*g)) := by
    apply ((((cn 6).mul s).mul ((cn 4).add s)).weaken (by simp; omega)).mono
    intro i
    rw [family,description]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.size_le_self _) _)
  exact ⟨fun i => Device.deterministic _ _,s,p,t.weaken (by simp),(t.add p).weaken (by simp)⟩

theorem bits : PolyCost (fun i => (output B N i).length) (17*g) :=
  (((cn 43).mul v.charge).weaken (by simp)).mono fun i =>
    (short _ _).trans (Nat.mul_le_mul_left _ (program_bound _ _))

theorem construction (A : Builder) :
    PolyCost (fun i => (A.machine (source B N i).length).cost) (6*g*A.e) ∧
    ∀ i, PMF.map load ((A.machine (source B N i).length).run (source B N i)) =
      PMF.pure (family B N i) :=
  ⟨A.cost v.input,fun _ => A.produces _ _⟩
end Growth

end ExpLUTSaved.Uniform.Switch
