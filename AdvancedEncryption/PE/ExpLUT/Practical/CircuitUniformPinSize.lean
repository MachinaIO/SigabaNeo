import PE.ExpLUT.Practical.CircuitUniformKeyFees
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}

namespace Size
variable {a b c d e : ℕ} {m n r u v : ℕ → ℕ}
local notation "cn" => PolyCost.const

open FinitePE
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.KeyNet.Bounds
open Moving
variable {P : ℕ → Params} (H : ∀ i, FinitePE.Fits (P i))
  {K D : ℕ → ℕ} (k : PolyCost K d) (w : PolyCost D d)

open Calibrated (anchorCharge retryCharge classicCharge probeCharge testBudget)
open Depth.EndKey (input work)
open BlockSampler
variable {J : ∀ i, InputData (P i)} {f : ℕ → Factors} (z : ∀ i, Initialized (J i).profile (f i))
    {L : ℕ → ℕ} (l : PolyCost L d) (j : PolyCost (fun i => (J i).data.bits) d)

open Calibrated (key basic indexed retried pickTest rowTest keyPlan Request prefixSize choiceCount spread)
open Depth.EndKey (run retryRun)
open Adjustable (totalCost)
open Param (Rotation)

def pinsCount {p : Params} (a : InputData p) (k : ℕ) :=
  Adjustable.fields k+(Rotation.count a+((a.data.bits+a.data.bits)+((a.data.bits+a.data.bits)+
    ((a.data.bits+a.data.bits)+((a.data.bits+a.data.bits)+(choiceCount a.data.bits+
      (spread p a.data.bits+(70*64+70*64))))))))

def witness {p : Params} {a : InputData p} {b : Factors} (s : Initialized a.profile b) (k : ℕ) :
    Request a k := ⟨⟨⟨0,0,0⟩,Nat.two_pow_pos _,Nat.two_pow_pos _⟩,⟨a,le_rfl,rfl,b,s,a.admissible⟩,b⟩

include H j l
theorem prefix_fee : PolyCost (fun i => prefixSize (J i) (L i)) d := by
  have b := ExpLUTSaved.dimensions H
  have c := (cn 129).add (j.add (cn 9))
  have a := (cn 64).add l
  have f := (cn 130).add (a.add a)
  have r := (b.n.mul b.n).mul ((cn 2).mul ((cn 2).mul j))
  have g := b.limbs.mul (b.n.mul ((bounded H (fun p _ => p.digitsPerLimb)).mul c))
  exact ((((f.add r).add ((cn 8).mul j)).add c).add g).weaken (by simp)

theorem pins : PolyCost (fun i => pinsCount (J i) (L i)) (3*d) := by
  have a := ((prefix_fee H l j).add (cn (70*64+70*64))).weaken (b := 3*d) (by simp; omega)
  apply a.mono
  intro i
  unfold pinsCount prefixSize
  omega

end Size
end ExpLUTSaved.Uniform.Portable
