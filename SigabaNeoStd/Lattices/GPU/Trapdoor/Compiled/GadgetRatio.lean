import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetIntervalModel

/-!
# Signed floor hint for the three kinds of gadget draws

The numerator is assembled by the same two downward conversions and
one downward addition as in the filter. Its magnitude is enclosed by
`split_bounds`. The conversion of the divisor and the division use
nearest with ties to even. Together the errors preserve the one-unit
bound needed by the integer corrections.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Hint
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor
open Double Double.PTX
open Sum.DecisionFirst (convertOp convertOp_of)
open Sum.DecisionFirst.FP (alu_defined)

set_option exponentiation.threshold 2048

variable {v : ℤ} {D : ℕ}

abbrev floorOp : AluOp := .fcvtS64 f64 .rm false

def negative (v : ℤ) : Bool := decide (v < 0)
def sign (v : ℤ) : ℕ := (negative v).toNat
def negated (n : ℕ) := (PTX.alu .neg .rn).apply [splitWord .rm n]

def rounded (v : ℤ) : ℕ :=
  AluOp.selp.apply [negated v.natAbs,splitWord .rm v.natAbs,sign v]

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

private theorem range {e x : ℝ} (hx : Span 1 129 x) (hD : 0 < D) (hd : D < 2^63)
    (b : Geometric.Near D e) : 0 < e ∧ InRange (x / e) := by
  have d0 : (1:ℝ) ≤ D := by exact_mod_cast hD
  have d1 : (D:ℝ) < 2^63 := by exact_mod_cast hd
  rw [Geometric.Near,abs_of_nonneg (by positivity : (0:ℝ) ≤ D),abs_le] at b
  have l : 1/2 ≤ e := by linarith
  have u : e ≤ 2^64 := by linarith
  have he : 0 < e := by linarith
  refine ⟨he,?_⟩
  rcases hx with rfl|⟨a,c⟩
  · left; simp
  right
  rw [le_div_iff₀ he,div_le_iff₀ he]
  constructor <;> linarith

private theorem div_spec {x : ℕ} {m : ℝ} {neg : Bool} {e : ℝ} (h : Represents neg x m)
    (h' : Represents false (divisor D) e) (he : 0 < e) (hr : InRange (m / e)) :
    (PTX.alu .div .rn).unspec [x,divisor D] = none ∧
    ∃ y, Represents neg (quotient x D) y ∧
      Geometric.Near (if neg then -(m / e) else m / e) (if neg then -y else y) := by
  obtain ⟨a,k,ha,va⟩ := h
  obtain ⟨b,l,hb,vb⟩ := h'
  have bp : 0 < b := by
    by_contra! z
    simp [vb,show b = 0 by omega] at he
  have eq : (a:ℝ) / b * 2^(k-l) = m / e := by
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

private theorem close {m q : ℝ} (hd : 0 < D) (hr : |(v:ℝ) / D| ≤ 2^39)
    (hm : 0 ≤ m) (lo : (v.natAbs:ℝ) * (1 - 3 / 2^52) ≤ m) (hi : m ≤ v.natAbs)
    (err : let a := if negative v then -m else m
           |q - a / D| ≤ |a / D| / 2^51) : |q - (v:ℝ) / D| < 1 := by
  let a := if negative v then -m else m
  have dp : (0:ℝ) < D := by exact_mod_cast hd
  have e : |a| = m := by unfold a; split <;> simp [abs_of_nonneg hm]
  have rel : |a - (v:ℝ)| ≤ |(v:ℝ)| * (3 / 2^52) := by
    rw [Nat.cast_natAbs,Int.cast_abs] at hi lo
    unfold a negative
    rw [abs_le]
    simp only [decide_eq_true_eq]
    split
    · rename_i hv
      rw [abs_of_neg (show (v:ℝ) < 0 by exact_mod_cast hv)] at *
      constructor <;> linarith
    · rename_i hv
      rw [abs_of_nonneg (show (0:ℝ) ≤ v by exact_mod_cast le_of_not_gt hv)] at *
      constructor <;> linarith
  have eq : |a / D| ≤ |(v:ℝ) / D| := by
    rw [abs_div,abs_div,e]
    rw [Nat.cast_natAbs,Int.cast_abs] at hi
    exact div_le_div_of_nonneg_right hi (abs_nonneg _)
  have small : |a / D - (v:ℝ) / D| ≤ |(v:ℝ) / D| * (3 / 2^52) := by
    rw [← sub_div,abs_div,abs_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right rel (abs_nonneg _)
  change |q - a / D| ≤ |a / D| / 2^51 at err
  exact (abs_sub_le q (a / D) ((v:ℝ) / D)).trans_lt (by linarith only [small,err,eq,hr])

theorem hint (hv : v.natAbs < 2^128) (hD : 0 < D) (hd : D < 2^63)
    (hr : |(v:ℝ) / D| ≤ 2^39) :
    (PTX.alu .neg .rn).unspec [splitWord .rm v.natAbs] = none ∧
    (convertOp .rn).unspec [D] = none ∧
    (PTX.alu .div .rn).unspec [rounded v,divisor D] = none ∧
    ∃ f : ℤ, floorOp.apply [quotient (rounded v) D] = ofInt 64 f ∧
      |f - v / D| ≤ 1 ∧ |f| ≤ 2^39+1 := by
  let m := Double.split down v.natAbs
  have mag := (splitWord_eq hv).1
  have span := (Span.split hv).1
  have neg := PTX.negate mag (span.range (by decide) (by decide))
  have input : Represents (negative v) (rounded v) m := by
    unfold rounded sign
    cases negative v
    · exact mag
    · exact neg
  obtain ⟨ok,e,d,b⟩ := divisor_spec hd
  obtain ⟨ep,inRange⟩ := range span hD hd b
  obtain ⟨ok',y,result,near⟩ := div_spec input d ep inRange
  let q := if negative v then -y else y
  let a := if negative v then -m else m
  have err : |q - a / D| ≤ |a / D| / 2^51 := by
    apply Geometric.hint_error (a := a) (e := e) (by exact_mod_cast hD) _ b
    · unfold a
      rw [ite_div,neg_div]
      exact near
    · simp only [Geometric.Near,sub_self,abs_zero]
      positivity
  have bounds := split_bounds v.natAbs
  have clos := close hD hr bounds.nonneg bounds.lower.1 bounds.lower.2 err
  have size : |⌊q⌋| ≤ 2^39+1 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp clos
    obtain ⟨rl,ru⟩ := abs_le.mp hr
    rw [abs_le]
    refine ⟨Int.le_floor.mpr ?_,Int.floor_le_iff.mpr ?_⟩ <;> push_cast <;> linarith
  refine ⟨alu_defined neg,ok,ok',⌊q⌋,result.signed_floor ?_,?_,size⟩
  · change -(2:ℤ)^63 ≤ ⌊q⌋ ∧ ⌊q⌋ < 2^63
    rw [abs_le] at size
    omega
  · rw [← Geometric.floor_center]
    exact Geometric.floor_close clos

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Hint
