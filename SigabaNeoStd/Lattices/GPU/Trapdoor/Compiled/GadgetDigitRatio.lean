import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitConvert
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftHint

/-!
# The digit floor hint with a rounded, variable divisor

The numerator is exact. The norm is a positive integer below 2^63 and
can round in the unsigned conversion. Both that conversion and the
subsequent division are covered by the relative error bound of Hint.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitHint
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor
open Double Double.PTX
open Sum.DecisionFirst (convertOp convertOp_of)
open LiftHint (floorOp)
open DigitConvert (word negative)
set_option exponentiation.threshold 2048

variable {v : ℤ} {n d D : ℕ}

def divisor (D : ℕ) := (convertOp .rn).apply [D]
def quotient (x D : ℕ) := (PTX.alu .div .rn).apply [x,divisor D]

private theorem divisor_spec (hd : D < 2^63) :
    (convertOp .rn).unspec [D] = none ∧
    ∃ e : ℝ, Represents false (divisor D) e ∧ Geometric.Near D e := by
  have h64 : D < 2^64 := by omega
  have a : (D:ℝ) / (1:ℕ) * 2^(0:ℤ) = D := by simp
  have r := nearest_round false D 1 0 (by decide) (by rw [a]; exact inRange_nat D h64)
  dsimp only at r
  rw [a] at r
  obtain ⟨w,e,hw,he,b⟩ := r
  obtain ⟨ok,eq⟩ := convertOp_of h64 hw
  change divisor D = w at eq
  rw [eq]
  exact ⟨ok,e,he,b⟩

private theorem range {e : ℝ} (hn : n < 2^71) (hD : 0 < D) (hd : D < 2^63)
    (b : Geometric.Near D e) : 0 < e ∧ InRange ((n:ℝ) / e) := by
  have d0 : (1:ℝ) ≤ D := by exact_mod_cast hD
  have d1 : (D:ℝ) < 2^63 := by exact_mod_cast hd
  rw [Geometric.Near,abs_of_nonneg (by positivity : (0:ℝ) ≤ D),abs_le] at b
  have l : 1/2 ≤ e := by linarith
  have u : e ≤ 2^64 := by linarith
  have he : 0 < e := by linarith
  refine ⟨he,?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|h
  · left; simp
  have a : (1:ℝ) ≤ n := by exact_mod_cast h
  have c : (n:ℝ) < 2^71 := by exact_mod_cast hn
  right
  rw [le_div_iff₀ he,div_le_iff₀ he]
  constructor <;> linarith

private theorem div_spec {x : ℕ} {neg : Bool} {e : ℝ} (h : Represents neg x n)
    (h' : Represents false (divisor D) e) (he : 0 < e) (hr : InRange ((n:ℝ) / e)) :
    (PTX.alu .div .rn).unspec [x,divisor D] = none ∧
    ∃ y, Represents neg (quotient x D) y ∧
      Geometric.Near (if neg then -((n:ℝ) / e) else (n:ℝ) / e) (if neg then -y else y) := by
  obtain ⟨a,k,ha,va⟩ := h
  obtain ⟨b,l,hb,vb⟩ := h'
  have bp : 0 < b := by
    by_contra! z
    simp [vb,show b = 0 by omega] at he
  have eq : (a:ℝ) / b * 2^(k-l) = (n:ℝ) / e := by
    rw [va,vb,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),div_mul_div_comm]
  have r := nearest_round neg a b (k-l) bp (by rw [eq]; exact hr)
  dsimp only at r
  rw [eq] at r
  obtain ⟨w,y,hw,rep,near⟩ := r
  have ev : Arith.div.eval .rn ([x,divisor D].map (f64.ex false)) =
      .num neg a b (k-l) := by
    simp [ha,hb,Arith.eval,Ex.div,bp.ne']
  rw [← ev] at hw
  obtain ⟨e1,e2⟩ := evaluated hw
  rw [quotient,e1]
  exact ⟨e2,y,rep,near⟩

/-- PC 2601 to 2603. The result is the floor of a value within one of
the exact center, so the integer correction needs at most one step. -/
theorem hint (he : v.natAbs = n * 2^d) (small : n < 2^41) (hw : d ≤ 30)
    (hD : 0 < D) (hd : D < 2^63) (hr : |(v:ℝ) / D| ≤ 2^39) :
    let x := word (negative v) n d
    (convertOp .rn).unspec [D] = none ∧
      (PTX.alu .div .rn).unspec [x,divisor D] = none ∧
      ∃ f : ℤ, floorOp.apply [quotient x D] = ofInt 64 f ∧ |f - v / D| ≤ 1 ∧ |f| ≤ 2^39+1 := by
  dsimp only
  have zero : n = 0 → negative v = false := by
    intro a
    rw [a,Nat.zero_mul] at he
    simp [negative,show v = 0 by omega]
  have input := DigitConvert.word_spec (negative v) small hw zero
  rw [← he] at input
  obtain ⟨ok,e,divisor',b⟩ := divisor_spec hd
  obtain ⟨ep,inRange⟩ := range (he.symm ▸ DigitConvert.weighted_lt small hw : v.natAbs < 2^71) hD hd b
  obtain ⟨ok',y,result,near⟩ := div_spec input divisor' ep inRange
  have eq : (if negative v then -((v.natAbs:ℝ)/e) else (v.natAbs:ℝ)/e) = (v:ℝ)/e := by
    rw [Nat.cast_natAbs,Int.cast_abs]
    simp only [negative,decide_eq_true_eq]
    split
    · rename_i hv
      rw [abs_of_neg (by exact_mod_cast hv : (v:ℝ) < 0),neg_div,neg_neg]
    · rename_i hv
      rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt hv : 0 ≤ (v:ℝ))]
  rw [eq] at near
  let q := if negative v then -y else y
  have qh : Geometric.Hint v D q := ⟨v,e,by simp only [Geometric.Near,sub_self,abs_zero]; positivity,b,near⟩
  refine ⟨ok,ok',⌊q⌋,result.hint_word hD qh hr,?_,(Geometric.sample_floor hD qh hr).2.1⟩
  rw [← Geometric.floor_center]
  exact Geometric.floor_close ((Geometric.hint_close hD qh hr).trans_lt (by norm_num))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitHint
