import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCenter

/-! # Definedness of the signed binary64 quotient hint -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 42000
set_option maxHeartbeats 5600000


open Lachesis.Float
open Double Double.PTX
open Screen (alu_defined cvt_defined)

namespace Hint

set_option exponentiation.threshold 1024

variable {a b n : ℕ} {x y : ℝ} {s : Bool}

private theorem nearest_span {i j : ℕ} (h : Span i j x) (g : Geometric.Near x y) :
    Span (i+1) (j+1) y := by
  rw [Geometric.Near,abs_le] at g
  rcases h with rfl|⟨l,u⟩
  · left;simp at g;exact le_antisymm g.2 g.1
  have x0 := (by positivity : (0:ℝ) < 1/2^i).le.trans l
  rw [abs_of_nonneg x0] at g
  right
  rw [pow_succ,pow_succ,← div_div]
  constructor <;> linarith

theorem cast (h : n < 2^64) :
    ∃ x, Represents false (cvt 64 n) x ∧ Span 1 65 x := by
  have a : (n:ℝ) / (1:ℕ) * 2^(0:ℤ) = n := by simp
  have r := nearest_round false n 1 0 (by decide) (by rw [a]; exact inRange_nat n h)
  dsimp only at r
  rw [a] at r
  obtain ⟨w,x,hw,hx,b⟩ := r
  have e : (CvtSrc.int 64 false).ex false n = .num false n 1 0 := by
    change Ex.num (decide (((n % 2^64 : ℕ) : ℤ) < 0)) (n % 2^64 : ℕ) 1 0 = _
    rw [Nat.mod_eq_of_lt h];simp
  have eq : cvt 64 n = w := by
    simp [PTX.cvt,AluOp.apply,AluOp.lanes,show List.range 1 = [0] by rfl,e,cvtFtz,hw]
  exact ⟨x,eq.symm ▸ hx,nearest_span (Span.int h) b⟩

theorem product (ha : Represents s a x) (hb : Represents false b y)
    (h : Span 2 194 (x*y)) :
    ∃ z, Represents s ((PTX.alu .mul .rn).apply [a,b]) z ∧ Span 3 195 z ∧ Nearest (x*y) z := by
  obtain ⟨u,k,hu,hx⟩ := ha
  obtain ⟨v,l,hv,hy⟩ := hb
  have eq : (↑(u*v:ℕ):ℝ) / (1:ℕ) * 2^(k+l) = x*y := by
    rw [hx,hy,Nat.cast_one,div_one,Nat.cast_mul,zpow_add₀ (by norm_num)];ring
  have r := nearest_exact s (u*v) 1 (k+l) (by decide)
    (by rw [eq];exact h.range (by decide) (by decide))
  dsimp only at r
  rw [eq] at r
  obtain ⟨w,z,hw,hz,near,bound⟩ := r
  have ev : Arith.mul.eval .rn ([a,b].map (f64.ex false)) = .num s (u*v) 1 (k+l) := by
    simp [hu,hv,Arith.eval,Ex.mul]
  rw [← ev] at hw
  rw [(evaluated hw).1]
  refine ⟨z,hz,nearest_span h ?_,near⟩
  cases s
  · exact bound
  · simpa only [Geometric.Near,ite_true,neg_sub_neg,abs_neg,abs_sub_comm (x*y) z] using bound

theorem divide (ha : Represents s a x) (hb : Represents false b y)
    (hx : Span 3 195 x) (hy : Span 1 129 y) (pos : 0 < y) :
    (PTX.alu .div .rn).unspec [a,b] = none ∧ InRange (x/y) ∧
      ∃ z, Represents s ((PTX.alu .div .rn).apply [a,b]) z ∧ Nearest (x/y) z := by
  obtain ⟨u,k,hu,vx⟩ := ha
  obtain ⟨v,l,hv,vy⟩ := hb
  have vp : 0 < v := by
    by_contra! z
    simp [vy,show v = 0 by omega] at pos
  have eq : (u:ℝ)/v * 2^(k-l) = x/y := by
    rw [vx,vy,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),div_mul_div_comm]
  obtain ⟨lo,hi⟩ := hy.resolve_left pos.ne'
  have inv : Span 129 1 (1/y) := by
    right
    refine ⟨one_div_le_one_div_of_le pos hi,?_⟩
    simpa using one_div_le_one_div_of_le (by positivity : (0:ℝ) < 1/2^1) lo
  have range := (hx.prod inv).range (by decide) (by decide)
  rw [← mul_div_assoc,mul_one] at range
  have t := nearest_exact s u v (k-l) vp (by rw [eq];exact range)
  dsimp only at t
  rw [eq] at t
  obtain ⟨w,z,hw,hz,near,_⟩ := t
  have ev : Arith.div.eval .rn ([a,b].map (f64.ex false)) = .num s u v (k-l) := by
    simp [hu,hv,Arith.eval,Ex.div,vp.ne']
  rw [← ev] at hw
  exact ⟨(evaluated hw).2,range,z,(evaluated hw).1.symm ▸ hz,near⟩

end Hint

namespace Stage
variable {p : Plan} (b : Stage p)

def signedWord :=
  let x := splitWord .rm b.magnitude
  choose ((PTX.alu .neg .rn).apply [x]) x b.sign

def weighted := (PTX.alu .mul .rn).apply [b.signedWord,cvt 64 b.factor]
def approx := (PTX.alu .div .rn).apply [b.weighted,splitWord .rm b.divisor]

/-- Ordered comparisons with −2^55 and 2^55. -/
def outside := taken (either
  ((AluOp.fsetp ⟨true,false,false,false⟩ f64 false 1).apply [b.approx,0xc360000000000000])
  (PTX.gt b.approx 0x4360000000000000))

def guess := (AluOp.fcvtS64 f64 .rm false).apply [b.approx]

theorem guess_lt : b.guess < 2^64 := by
  change (f64.ex false b.approx).signed64 .rm < _
  cases f64.ex false b.approx with
  | nan c => cases c <;> decide
  | inf s => cases s <;> decide
  | num s n d q => cases s <;> simp only [Ex.signed64,ofInt,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem signed_rep :
    Represents (decide (b.center < 0)) b.signedWord (Double.split down b.magnitude) := by
  have f := (splitWord_eq b.magnitude_lt).1
  have n := negate f ((Span.split b.magnitude_lt).1.range (by decide) (by decide))
  rw [signedWord]
  unfold sign
  cases decide (b.center < 0)
  · exact f
  · exact n

variable {b}

theorem Valid.hint (h : b.Valid) :
    (Screen.toDouble 64).unspec [b.factor] = none ∧
    (PTX.alu .mul .rn).unspec [b.signedWord,cvt 64 b.factor] = none ∧
    (PTX.alu .div .rn).unspec [b.weighted,splitWord .rm b.divisor] = none := by
  obtain ⟨x,f,fx⟩ := Hint.cast h.factor_lt
  obtain ⟨y,w,wy,_⟩ := Hint.product b.signed_rep f ((Span.split b.magnitude_lt).1.prod fx)
  have pos : 0 < Double.split down b.divisor :=
    (mul_pos (show (0:ℝ) < b.divisor by exact_mod_cast h.divisor_range.1)
      (by norm_num : (0:ℝ) < 1-3/2^52)).trans_le (split_bounds b.divisor).lower.1
  exact ⟨cvt_defined f,alu_defined w,(Hint.divide w (splitWord_eq h.divisor_range.2).1
    wy (Span.split h.divisor_range.2).1 pos).1⟩

end Stage

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
