import PE.ExpLUT.Practical.CircuitUniformBillTotal

/-! Explicit degrees for the closed register compiler on arbitrary
calibrated public tables. No polynomial degree is selected by choice. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Wiring
open Turing.MultiTapeTM
variable {m n i j k r u : ℕ} {x y z : List Bool}

open Portable (shape)
open Batch (Query)
open Calibrated (Request input prefixSize)
open BlockSampler FinitePE
variable {p : Params} {J : KeyNet.InputData p} {f : Factors} (h : Fits p)
  (b : Initialized J.profile f) {t : ℕ}

open Meter (units serialized)
local notation "cn" => PolyCost.const

def volume (k t : ℕ) (q : Query) := units (shape h b k) q t (count J k q)

theorem total (t : ℕ) (d : Request J k) (q : Query) :
    (Calibrated.generate h b k (input t d q)).length ≤ 24000*(volume h b k t q)^2 := by
  have x := serialized (shape h b k) q t (pins d q)
  rw [pin_length] at x
  have y := agreement (shape h b k) (input t d q)
  rw [Portable.shape_eq,pin_eq] at y
  rw [←y]; exact x

theorem latency (k t : ℕ) (q : Query) :
    (build h b k t q).time ≤ 24000*(volume h b k t q)^2 * (2*count J k q+1) := by
  let x := List.replicate (count J k q) false
  have v := (compiler (shape h b k) q t (count J k q)).time (x := x) (by simp [x])
  have l := serialized (shape h b k) q t x
  rw [show x.length = count J k q by simp [x]] at l
  exact v.trans (Nat.mul_le_mul_right _ l)

variable {P : ℕ → Params} (H : ∀ i, Fits (P i)) {g : ℕ}
  {I : ∀ i, KeyNet.InputData (P i)} {F : ℕ → Factors} (Z : ∀ i, Initialized (I i).profile (F i))
  {L T : ℕ → ℕ} {Q : ℕ → Query} (D : ∀ i, Request (I i) (L i))

structure Growth (P : ℕ → Params) (I : ∀ i, KeyNet.InputData (P i))
    (L T : ℕ → ℕ) (Q : ℕ → Query) (g : ℕ) : Prop where
  limit : PolyCost L g
  precision : PolyCost (fun i => (I i).data.bits) g
  trap : PolyCost (fun i => Portable.Size.scale (P i).sigmaT) g
  err : PolyCost (fun i => Portable.Size.scale (P i).sigmaChi) g
  depth : PolyCost T g
  repeats : PolyCost (fun i => (Q i).2.2) g

include H
theorem count_charge (r : Growth P I L T Q g) :
    PolyCost (fun i => count (I i) (L i) (Q i)) g := by
  have p := Portable.Size.prefix_fee H r.limit r.precision
  apply ((p.add (cn (70*64+70*64))).weaken (by simp)).mono
  intro i
  unfold count
  split_ifs <;> omega

include Z
theorem volume_charge (r : Growth P I L T Q g) :
    PolyCost (fun i => volume (H i) (Z i) (L i) (T i) (Q i)) (7*g) := by
  have s := Portable.Size.shape_size H Z r.limit r.precision r.trap r.err
  unfold Portable.Size.Short at s
  exact (((r.repeats.add r.depth).add (cn 1)).mul
    (((s.add (count_charge H r)).add r.depth).add (cn 1))).weaken (by simp; omega)

theorem sheet (a : ∀ i, Fits (Depth.atDepth (P i) (T i))) (r : Growth P I L T Q g) :
    let M := fun i => build (H i) (Z i) (L i) (T i) (Q i)
    let X := fun i => pins (D i) (Q i)
    let A := fun i => Calibrated.generate (H i) (Z i) (L i) (input (T i) (D i) (Q i))
    PolyCost (fun i => (X i).length) g ∧
    Virtual.Charges M (15*g) 1 ∧ Assembler.Budget A (14*g) ∧
    ∀ i, Tables.Result (fun _ => M i) (X i) (A i) (Calibrated.target (a i) (D i) (Q i)) := by
  let N := fun i => count (I i) (L i) (Q i)
  let X := fun i => pins (D i) (Q i)
  let W := fun i => compiler (shape (H i) (Z i) (L i)) (Q i) (T i) (N i)
  have eq : ∀ i, (X i).length = N i := fun i => pin_length _ _
  have n := count_charge H r
  have l := ((cn 24000).mul ((volume_charge H Z r).pow 2)).weaken (b := 14*g) (by simp; omega)
  have f := l.mono (fun i => total (H i) (Z i) (T i) (D i) (Q i))
  refine ⟨n.mono fun i => (eq i).le,?_,Assembler.poly f,
    fun i => registers (H i) (Z i) (a i) (D i) (Q i)⟩
  rw [show 15*g = 14*g+g by omega]
  refine charges W n X eq (f.mono ?_)
  intro i
  have y := agreement (shape (H i) (Z i) (L i)) (input (T i) (D i) (Q i))
  rw [pin_eq,Portable.shape_eq] at y
  exact (congrArg List.length y).le

end Wiring
end ExpLUTSaved.Uniform
