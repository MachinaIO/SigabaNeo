import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixLoads
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixAccumulate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixReduce
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Dot

/-!
# The four strided sums of the raw matrix kernel

The loop starts at one of the four thread rows. With at most 196
terms it takes at most 49 steps in each thread. The pending counter
therefore never reaches the flush at 63, and the low and high words
together represent the exact running sum.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Roots (modulus)
open Transform Finset

/-- All the data needed by one thread of the product. The two input
vectors are logical views, so these loads also cover negative strides. -/
structure Factors (e : Env Reg Loc) (R : WriteSet) (M : Mem) (a : Bool)
    (inner cols row col limb k : ℕ) (x y : Fin inner → ℕ) : Prop where
  inner_le : inner ≤ 196
  cols_lt : cols < 2^32
  col_lt : col < cols
  bottom : (row+1)*inner ≤ 2^32
  rightSize : inner*cols ≤ 2^32
  limb_lt : limb < 2
  word_lt : k < 1024
  xlt : ∀ j, x j < modulus a
  ylt : ∀ j, y j < modulus a
  data : ∃ left right,
    Reads e R M (262144+48*limb) left ∧ Reads e R M (524288+48*limb) right ∧
    ∀ j : Fin inner, Load e R M .generic 4 (left.atCell row j k) (x j) ∧
      Load e R M .generic 4 (right.atCell j col k) (y j)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {a : Bool} {inner cols row col limb lane k i n w start : ℕ}
  {x y : Fin inner → ℕ}

def location (limb lane start k row col : ℕ) : SymRegs :=
  [(0,u limb),(3,u lane),(5,u start),(23,u k),(30,u row),(35,u col)]

def remaining (a : Bool) (inner cols row col limb lane start k : ℕ) : SymRegs :=
  [(11,u cols),(63,u (row*inner)),(64,u (262144+48*limb)),(65,u (col*inner)),(66,1),
   (67,u cols),(68,u (524288+48*limb)),(41,u (modulus a))] ++ location limb lane start k row col

def sumRegs (a : Bool) (inner cols row col limb lane start k i n w : ℕ) : SymRegs :=
  [(61,u (w%2^64)),(62,u (w/2^64)),(91,u n),(58,u i),(56,63),(10,u inner)] ++
    remaining a inner cols row col limb lane start k

def lastRegs (a : Bool) (limb lane start k row col w : ℕ) : SymRegs :=
  product a w ++ ((56,63)::location limb lane start k row col)

def loopPc (i m : ℕ) := if i < m then 97 else 907

def loopRegs (a : Bool) (inner cols row col limb lane start k i n w : ℕ) : SymRegs :=
  if i < inner then sumRegs a inner cols row col limb lane start k i n w
  else lastRegs a limb lane start k row col w

theorem nextTerm (hc : (P.env t).code = raw_matrix_mul_kernel.body) (hw : (P.env t).window = 0)
    (h : Factors (P.env t) R M a inner cols row col limb k x y)
    (hi : i < inner) (hn : n < 49) (hwid : w < 2^100)
    (hs : Abs s 97 (sumRegs a inner cols row col limb lane start k i n w)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (loopPc (i+4) inner) (loopRegs a inner cols row col limb lane start k (i+4) (n+1)
        (w + x ⟨i,hi⟩ * y ⟨i,hi⟩)) := by
  have hm := h.inner_le
  have hr := h.bottom
  rw [Nat.succ_mul] at hr
  have hi' := (Nat.mul_le_mul_right cols hi).trans h.rightSize
  rw [Nat.succ_mul] at hi'
  have hj := h.col_lt
  have hp := Roots.modulus_lt a
  have hx : x ⟨i,hi⟩ < 2^32 := (h.xlt _).trans (by omega)
  have hy : y ⟨i,hi⟩ < 2^32 := (h.ylt _).trans (by omega)
  obtain ⟨left,right,readL,readR,data⟩ := h.data
  obtain ⟨ldl,ldr⟩ := data ⟨i,hi⟩
  let extra : SymRegs := [(61,u (w%2^64)),(62,u (w/2^64)),(91,u n),(56,63),
    (41,u (modulus a)),(0,u limb),(3,u lane),(5,u start),(30,u row)]
  obtain ⟨_,l,hl⟩ := operands (ρ := extra) (N := N) left right hc hw
    (by simp [extra]) hi hj (by omega) (by omega) (by omega) h.cols_lt h.limb_lt
    hx hy readL readR ldl ldr (hs.sub (Live.sub (by live)))
  obtain ⟨z,l',hz⟩ := accumulate (ρ := remaining a inner cols row col limb lane start k)
    (R := R) (M := M) (N := N) hc hw hx hy hwid hn hi hm
    (by simp [remaining,location]) (hl.sub (Live.sub (by live)))
  refine ⟨z,l.before l',?_⟩
  unfold loopRegs
  split
  · exact hz
  · exact hz.sub (Live.sub (by live))

def subtotal (x y : Fin inner → ℕ) (i f : ℕ) :=
  ∑ j ∈ range f, Dot.term (Dot.gather x) (Dot.gather y) inner (i+4*j)

theorem subtotal_done (x y : Fin inner → ℕ) (hi : inner ≤ i) (f : ℕ) :
    subtotal x y i f = 0 := by
  exact sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem subtotal_next (x y : Fin inner → ℕ) (hi : i < inner) (f : ℕ) :
    subtotal x y i (f+1) = x ⟨i,hi⟩ * y ⟨i,hi⟩ + subtotal x y (i+4) f := by
  rw [subtotal,sum_range_succ',add_comm]
  simp only [Nat.mul_zero,Nat.add_zero]
  rw [show Dot.term (Dot.gather x) (Dot.gather y) inner i = x ⟨i,hi⟩ * y ⟨i,hi⟩ by
    simp [Dot.term,Dot.gather,hi]]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => by rw [show i+4*(j+1) = i+4+4*j by omega])

theorem terms (hc : (P.env t).code = raw_matrix_mul_kernel.body) (hw : (P.env t).window = 0)
    (h : Factors (P.env t) R M a inner cols row col limb k x y)
    (f : ℕ) (hf : inner ≤ i + 4*f) (hn : 4*n ≤ i) (hwid : w ≤ n * 2^62)
    (hs : Abs s (loopPc i inner) (loopRegs a inner cols row col limb lane start k i n w)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 907 (lastRegs a limb lane start k row col (w + subtotal x y i f)) := by
  induction f generalizing i n w s with
  | zero =>
    have endLoop : inner ≤ i := by omega
    rw [subtotal_done _ _ endLoop,Nat.add_zero]
    simp only [loopPc,loopRegs,ite_eq_right (not_lt.mpr endLoop)] at hs
    exact ⟨_,Lane.nil s,hs⟩
  | succ f ih =>
    by_cases hi : i < inner
    · have hm := h.inner_le
      simp only [loopPc,loopRegs,hi,↓reduceIte] at hs
      obtain ⟨_,l,hl⟩ := nextTerm (N := N) hc hw h hi (by omega) (by omega) hs
      have bound := Dot.term_lt (modPositive a) (Roots.modulus_lt a) h.xlt h.ylt i
      simp [Dot.term,Dot.gather,hi] at bound
      rw [subtotal_next _ _ hi,← add_assoc]
      obtain ⟨z,l',hz⟩ := ih (i := i+4) (n := n+1) (w := w + x ⟨i,hi⟩ * y ⟨i,hi⟩)
        (by omega) (by omega) (by omega) hl
      exact ⟨z,l.before l',hz⟩
    · rw [subtotal_done _ _ (le_of_not_gt hi),Nat.add_zero]
      simp only [loopPc,loopRegs,ite_eq_right hi] at hs
      exact ⟨_,Lane.nil s,hs⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
