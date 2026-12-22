import PE.ExpLUT.Practical.CircuitUniformNoiseSize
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

theorem division (k : PolyCost K d) : PolyCost (fun i => divN (K i)) (3*d) := by
  have a := k.add (cn 1)
  have b := (((cmp k).add (k.mul (cn 4))).add (a.mul (cn 4))).add (cn 2)
  exact (k.mul (((a.mul (cn 5)).add b).add (a.mul (cn 3)))).weaken (by simp; omega)

theorem mass (k : PolyCost K d) : PolyCost (fun i => CDT.massCost (K i)) (2*d) :=
  ((((k.mul ((k.add k).mul (cn 8))).add (cn (70*CDT.fCost))).add
    (k.mul (cn 4))).add (cn (64*3))).weaken (by simp; omega)

theorem init_fee (k : PolyCost K d) : PolyCost (fun i => Adjustable.initFee (K i)) (2*d) := by
  have x := (cn 64).add k
  have y := x.add (cn 7)
  have start := ((cn 6).mul (((cn 6).add x).mul (cn 8))).add (y.mul (cn 5))
  have t := y.add (cn 129)
  have u := (y.mul (t.mul (cn 8))).add (mass t)
  have r := (cn 48).mul (start.add u)
  exact ((((cn (divN 130)).add r).add (cn (48*(70*5)))).add
    (cn (subN 70+48*Adjustable.cutFee))).weaken (by simp; omega)

include H k
theorem slot_fee : PolyCost (fun i => Adjustable.slotCost (P i) (K i)) (3*d) := by
  have h := ExpLUTSaved.dimensions H
  have w := ((cn 64).mul h.limbs).weaken (b := d) (by simp)
  have x := ((cn 64).add k).weaken (b := d) (by simp)
  have y := x.add (cn 7)
  have a := (y.add (cn 1)).weaken (b := d) (by simp)
  have b := a.add (cn 129)
  have sign := (a.mul (cn 3)).add (a.mul (cn 3))
  have m := (cn 47).mul ((cn (136*4)).add (y.mul (cn 3)))
  have g := (cn 64).add x
  have r := ((division x).add ((cn 64).mul (g.mul (cn 8)))).add (sub g)
  have mag := (m.add r).add (a.mul (cn 5))
  have weight := (a.mul (b.mul (cn 8))).add (mass b)
  have accept := ((weight.add (cn (Adjustable.scanCost 47 64))).add (cn (64*(128*8)))).add (cn (128*4))
  have triple := mag.add (((cn (Adjustable.scanCost 47 1)).add sign).add accept)
  have first := (cn 128).mul ((triple.add (cn 1)).add sign)
  have c := a.add (cn 1)
  have cut := ((c.mul (cn 5)).add (c.mul (cn 4))).add (cn 1)
  exact ((first.add (cut.add ((cn 0).add (ExpLUTSaved.KeyNet.Bounds.cast a w)))).add (cn 1)).weaken
    (by simp; omega)

theorem slots_fee (r : ℕ) : PolyCost (fun i => Adjustable.slotFees (P i) (K i) r) (3*d) := by
  have j := bounded H (fun p _ => choiceCost (SetupNet.small p))
  have b := ((slot_fee H k).add (cn 1)).add j
  exact (polyRows (lengths H).1 ((cn (r+1)).mul b)).weaken (by simp)

end Size
end ExpLUTSaved.Uniform.Portable
