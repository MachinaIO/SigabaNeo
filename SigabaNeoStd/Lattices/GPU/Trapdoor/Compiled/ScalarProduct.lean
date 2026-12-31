import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWord

/-!
# The unrolled product of two 128-bit values in 32-bit limbs

The white and gadget kernels multiply two 128-bit values with a four by four
schoolbook product. Every limb sits in a 64-bit register and holds less than
`2^32`. Row `j` multiplies the four column limbs by row limb `j`. It adds each
partial product to the low half of the cell above and to the upper half of the
cell on its left. The last cell of a row keeps its upper half for the next row.
No addition wraps, because two 32-bit halves and one partial product stay below
`2^64`.

`start` and `next` are the first and the later rows over arbitrary partial
products. `start_nat` and `next_nat` are their exact multiply and add
recurrences. `Mul` and `Square` fix the operand order of the compiled product
and of the compiled square, and `Mul.out_eq` and `Square.out_eq` identify the
eight output words with the words of the exact product.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Sum.DecisionFirst (shr_nat and_nat)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 512

/-- The four running sums of one row, least significant column first. -/
structure Quad where
  c0 : UInt64
  c1 : UInt64
  c2 : UInt64
  c3 : UInt64

/-- The first row: each cell adds a partial product to the upper half on its left. -/
def start (p0 p1 p2 p3 : UInt64) : Quad where
  c0 := p0
  c1 := shrw 64 p0 32 + p1
  c2 := shrw 64 (shrw 64 p0 32 + p1) 32 + p2
  c3 := shrw 64 (shrw 64 (shrw 64 p0 32 + p1) 32 + p2) 32 + p3

/-- A later row over the row `t` above it. -/
def next (t : Quad) (p0 p1 p2 p3 : UInt64) : Quad where
  c0 := p0 + (t.c1 &&& 4294967295)
  c1 := shrw 64 (p0 + (t.c1 &&& 4294967295)) 32 + (t.c2 &&& 4294967295) + p1
  c2 := shrw 64 (shrw 64 (p0 + (t.c1 &&& 4294967295)) 32 + (t.c2 &&& 4294967295) + p1) 32 +
    (t.c3 &&& 4294967295) + p2
  c3 := shrw 64 (shrw 64 (shrw 64 (p0 + (t.c1 &&& 4294967295)) 32 + (t.c2 &&& 4294967295) + p1)
    32 + (t.c3 &&& 4294967295) + p2) 32 + shrw 64 t.c3 32 + p3

/-- The value a row leaves above its output word, in units of the next word. -/
def Quad.pend (t : Quad) : ℕ :=
  t.c1.toNat % 2^32 + 2^32 * (t.c2.toNat % 2^32) + 2^64 * t.c3.toNat

/-- The value of four limbs. -/
def val (a0 a1 a2 a3 : UInt64) : ℕ :=
  a0.toNat + 2^32 * a1.toNat + 2^64 * a2.toNat + 2^96 * a3.toNat

theorem and_lt (x : UInt64) : (x &&& 4294967295).toNat < 2^32 := by
  rw [and_nat]
  omega

theorem shr32_nat (x : UInt64) : (shrw 64 x 32).toNat = x.toNat / 2^32 :=
  shr_nat x 32 32 rfl (by decide)

theorem shr_lt (x : UInt64) : (shrw 64 x 32).toNat < 2^32 := by
  have := x.toNat_lt
  rw [shr32_nat]
  omega

/-- The two halves of two 64-bit registers are the four limbs of their 128-bit value. -/
theorem val_halves (l h : UInt64) :
    val (l &&& 4294967295) (shrw 64 l 32) (h &&& 4294967295) (shrw 64 h 32) =
      l.toNat + 2^64 * h.toNat := by
  rw [val,and_nat,and_nat,shr32_nat,shr32_nat]
  omega

theorem val_lt {a0 a1 a2 a3 : UInt64} (h0 : a0.toNat < 2^32) (h1 : a1.toNat < 2^32)
    (h2 : a2.toNat < 2^32) (h3 : a3.toNat < 2^32) : val a0 a1 a2 a3 < 2^128 := by
  unfold val
  omega

private theorem prod_le {a b : ℕ} (ha : a < 2^32) (hb : b < 2^32) :
    a * b ≤ 18446744065119617025 :=
  Nat.mul_le_mul (show a ≤ 4294967295 by omega) (show b ≤ 4294967295 by omega)

/-- A product of two limbs does not wrap. -/
theorem mul_nat {a b : UInt64} (ha : a.toNat < 2^32) (hb : b.toNat < 2^32) :
    (a * b).toNat = a.toNat * b.toNat := by
  have := prod_le ha hb
  rw [UInt64.toNat_mul]
  omega

theorem mul_nat' {a b : UInt64} (ha : a.toNat < 2^32) (hb : b.toNat < 2^32) :
    (a * b).toNat = b.toNat * a.toNat := by
  rw [mul_nat ha hb,Nat.mul_comm]

section Rows
variable {p0 p1 p2 p3 : UInt64} {a0 a1 a2 a3 b : ℕ}

/-- The first row holds the limbs times `b`, exactly. -/
theorem start_nat (h0 : a0 < 2^32) (h1 : a1 < 2^32) (h2 : a2 < 2^32) (h3 : a3 < 2^32)
    (hb : b < 2^32) (e0 : p0.toNat = a0 * b) (e1 : p1.toNat = a1 * b)
    (e2 : p2.toNat = a2 * b) (e3 : p3.toNat = a3 * b) :
    (start p0 p1 p2 p3).c0.toNat % 2^32 + 2^32 * (start p0 p1 p2 p3).pend =
      (a0 + 2^32 * a1 + 2^64 * a2 + 2^96 * a3) * b := by
  have l0 := prod_le h0 hb
  have l1 := prod_le h1 hb
  have l2 := prod_le h2 hb
  have l3 := prod_le h3 hb
  rw [show (a0 + 2^32 * a1 + 2^64 * a2 + 2^96 * a3) * b =
    a0 * b + 2^32 * (a1 * b) + 2^64 * (a2 * b) + 2^96 * (a3 * b) by ring]
  generalize a0 * b = P0 at e0 l0
  generalize a1 * b = P1 at e1 l1
  generalize a2 * b = P2 at e2 l2
  generalize a3 * b = P3 at e3 l3
  have n1 : (start p0 p1 p2 p3).c1.toNat = P0 / 2^32 + P1 := by
    change (shrw 64 p0 32 + p1).toNat = _
    rw [UInt64.toNat_add,shr32_nat,e0,e1]
    omega
  have n2 : (start p0 p1 p2 p3).c2.toNat = (start p0 p1 p2 p3).c1.toNat / 2^32 + P2 := by
    change (shrw 64 (start p0 p1 p2 p3).c1 32 + p2).toNat = _
    rw [UInt64.toNat_add,shr32_nat,e2]
    omega
  have n3 : (start p0 p1 p2 p3).c3.toNat = (start p0 p1 p2 p3).c2.toNat / 2^32 + P3 := by
    change (shrw 64 (start p0 p1 p2 p3).c2 32 + p3).toNat = _
    rw [UInt64.toNat_add,shr32_nat,e3]
    omega
  have n0 : (start p0 p1 p2 p3).c0.toNat = P0 := e0
  unfold Quad.pend
  omega

/-- A later row adds the limbs times `b` to what the row above left pending, exactly. -/
theorem next_nat (t : Quad) (h0 : a0 < 2^32) (h1 : a1 < 2^32) (h2 : a2 < 2^32)
    (h3 : a3 < 2^32) (hb : b < 2^32) (e0 : p0.toNat = a0 * b) (e1 : p1.toNat = a1 * b)
    (e2 : p2.toNat = a2 * b) (e3 : p3.toNat = a3 * b) :
    (next t p0 p1 p2 p3).c0.toNat % 2^32 + 2^32 * (next t p0 p1 p2 p3).pend =
      t.pend + (a0 + 2^32 * a1 + 2^64 * a2 + 2^96 * a3) * b := by
  have l0 := prod_le h0 hb
  have l1 := prod_le h1 hb
  have l2 := prod_le h2 hb
  have l3 := prod_le h3 hb
  rw [show (a0 + 2^32 * a1 + 2^64 * a2 + 2^96 * a3) * b =
    a0 * b + 2^32 * (a1 * b) + 2^64 * (a2 * b) + 2^96 * (a3 * b) by ring]
  generalize a0 * b = P0 at e0 l0
  generalize a1 * b = P1 at e1 l1
  generalize a2 * b = P2 at e2 l2
  generalize a3 * b = P3 at e3 l3
  have t3 := t.c3.toNat_lt
  have n0 : (next t p0 p1 p2 p3).c0.toNat = P0 + t.c1.toNat % 2^32 := by
    change (p0 + (t.c1 &&& 4294967295)).toNat = _
    rw [UInt64.toNat_add,and_nat,e0]
    omega
  have n1 : (next t p0 p1 p2 p3).c1.toNat =
      (next t p0 p1 p2 p3).c0.toNat / 2^32 + t.c2.toNat % 2^32 + P1 := by
    change (shrw 64 (next t p0 p1 p2 p3).c0 32 + (t.c2 &&& 4294967295) + p1).toNat = _
    rw [UInt64.toNat_add,UInt64.toNat_add,shr32_nat,and_nat,e1]
    omega
  have n2 : (next t p0 p1 p2 p3).c2.toNat =
      (next t p0 p1 p2 p3).c1.toNat / 2^32 + t.c3.toNat % 2^32 + P2 := by
    change (shrw 64 (next t p0 p1 p2 p3).c1 32 + (t.c3 &&& 4294967295) + p2).toNat = _
    rw [UInt64.toNat_add,UInt64.toNat_add,shr32_nat,and_nat,e2]
    omega
  have n3 : (next t p0 p1 p2 p3).c3.toNat =
      (next t p0 p1 p2 p3).c2.toNat / 2^32 + t.c3.toNat / 2^32 + P3 := by
    change (shrw 64 (next t p0 p1 p2 p3).c2 32 + shrw 64 t.c3 32 + p3).toNat = _
    rw [UInt64.toNat_add,UInt64.toNat_add,shr32_nat,shr32_nat,e3]
    omega
  unfold Quad.pend
  omega

end Rows

/-- The eight output words of four rows, and zero above them. -/
def out (q0 q1 q2 q3 : Quad) : ℕ → UInt64
  | 0 => low32 q0.c0
  | 1 => low32 q1.c0
  | 2 => low32 q2.c0
  | 3 => low32 q3.c0
  | 4 => low32 q3.c1
  | 5 => low32 q3.c2
  | 6 => low32 q3.c3
  | 7 => low32 (shrw 64 q3.c3 32)
  | _ => 0

section Words
variable {q0 q1 q2 q3 : Quad} {T0 T1 T2 T3 : ℕ}

/-- Four chained rows leave the eight words of the sum of their shifted row products. -/
theorem out_words (e0 : q0.c0.toNat % 2^32 + 2^32 * q0.pend = T0)
    (e1 : q1.c0.toNat % 2^32 + 2^32 * q1.pend = q0.pend + T1)
    (e2 : q2.c0.toNat % 2^32 + 2^32 * q2.pend = q1.pend + T2)
    (e3 : q3.c0.toNat % 2^32 + 2^32 * q3.pend = q2.pend + T3) (k : ℕ) (hk : k < 8) :
    out q0 q1 q2 q3 k = u (Fixed.word (T0 + 2^32 * T1 + 2^64 * T2 + 2^96 * T3) k) := by
  apply UInt64.toNat_inj.mp
  rw [Sum.DecisionFirst.word_nat]
  have t := q3.c3.toNat_lt
  have e : T0 + 2^32 * T1 + 2^64 * T2 + 2^96 * T3 =
      q0.c0.toNat % 2^32 + 2^32 * (q1.c0.toNat % 2^32) + 2^64 * (q2.c0.toNat % 2^32) +
        2^96 * (q3.c0.toNat % 2^32) + 2^128 * (q3.c1.toNat % 2^32) +
        2^160 * (q3.c2.toNat % 2^32) + 2^192 * q3.c3.toNat := by
    unfold Quad.pend at e0 e1 e2 e3
    omega
  rw [e]
  unfold Fixed.word
  interval_cases k
  all_goals
    simp only [out,low32_toNat,shr32_nat]
    omega

/-- The upper half of the last cell is the top word of the sum. -/
theorem top_word (e0 : q0.c0.toNat % 2^32 + 2^32 * q0.pend = T0)
    (e1 : q1.c0.toNat % 2^32 + 2^32 * q1.pend = q0.pend + T1)
    (e2 : q2.c0.toNat % 2^32 + 2^32 * q2.pend = q1.pend + T2)
    (e3 : q3.c0.toNat % 2^32 + 2^32 * q3.pend = q2.pend + T3) :
    shrw 64 q3.c3 32 = u (Fixed.word (T0 + 2^32 * T1 + 2^64 * T2 + 2^96 * T3) 7) := by
  have h := out_words e0 e1 e2 e3 7 (by decide)
  rw [← h]
  apply UInt64.toNat_inj.mp
  have := shr_lt q3.c3
  change _ = (low32 (shrw 64 q3.c3 32)).toNat
  rw [low32_toNat]
  omega

end Words

/-! ## The compiled product

White instructions 245 to 320 and gadget instructions 509 to 584. The rows run
over the limbs of `x` and the columns over the limbs of `y`.
-/

namespace Mul
variable (x0 x1 x2 x3 y0 y1 y2 y3 : UInt64)

def row0 : Quad := start (y0 * x0) (y1 * x0) (y2 * x0) (x0 * y3)
def row1 : Quad := next (row0 x0 y0 y1 y2 y3) (y0 * x1) (y1 * x1) (y2 * x1) (x1 * y3)
def row2 : Quad := next (row1 x0 x1 y0 y1 y2 y3) (y0 * x2) (y1 * x2) (y2 * x2) (x2 * y3)
def row3 : Quad := next (row2 x0 x1 x2 y0 y1 y2 y3) (y0 * x3) (y1 * x3) (y2 * x3) (y3 * x3)

/-- Output word `k` of the compiled product. -/
def out : ℕ → UInt64 :=
  Product.out (row0 x0 y0 y1 y2 y3) (row1 x0 x1 y0 y1 y2 y3) (row2 x0 x1 x2 y0 y1 y2 y3)
    (row3 x0 x1 x2 x3 y0 y1 y2 y3)

variable {x0 x1 x2 x3 y0 y1 y2 y3}

theorem row0_nat (hx0 : x0.toNat < 2^32) (hy0 : y0.toNat < 2^32) (hy1 : y1.toNat < 2^32)
    (hy2 : y2.toNat < 2^32) (hy3 : y3.toNat < 2^32) :
    (row0 x0 y0 y1 y2 y3).c0.toNat % 2^32 + 2^32 * (row0 x0 y0 y1 y2 y3).pend =
      val y0 y1 y2 y3 * x0.toNat :=
  start_nat hy0 hy1 hy2 hy3 hx0 (mul_nat hy0 hx0) (mul_nat hy1 hx0) (mul_nat hy2 hx0)
    (mul_nat' hx0 hy3)

theorem row1_nat (hx1 : x1.toNat < 2^32) (hy0 : y0.toNat < 2^32) (hy1 : y1.toNat < 2^32)
    (hy2 : y2.toNat < 2^32) (hy3 : y3.toNat < 2^32) :
    (row1 x0 x1 y0 y1 y2 y3).c0.toNat % 2^32 + 2^32 * (row1 x0 x1 y0 y1 y2 y3).pend =
      (row0 x0 y0 y1 y2 y3).pend + val y0 y1 y2 y3 * x1.toNat :=
  next_nat _ hy0 hy1 hy2 hy3 hx1 (mul_nat hy0 hx1) (mul_nat hy1 hx1) (mul_nat hy2 hx1)
    (mul_nat' hx1 hy3)

theorem row2_nat (hx2 : x2.toNat < 2^32) (hy0 : y0.toNat < 2^32) (hy1 : y1.toNat < 2^32)
    (hy2 : y2.toNat < 2^32) (hy3 : y3.toNat < 2^32) :
    (row2 x0 x1 x2 y0 y1 y2 y3).c0.toNat % 2^32 + 2^32 * (row2 x0 x1 x2 y0 y1 y2 y3).pend =
      (row1 x0 x1 y0 y1 y2 y3).pend + val y0 y1 y2 y3 * x2.toNat :=
  next_nat _ hy0 hy1 hy2 hy3 hx2 (mul_nat hy0 hx2) (mul_nat hy1 hx2) (mul_nat hy2 hx2)
    (mul_nat' hx2 hy3)

theorem row3_nat (hx3 : x3.toNat < 2^32) (hy0 : y0.toNat < 2^32) (hy1 : y1.toNat < 2^32)
    (hy2 : y2.toNat < 2^32) (hy3 : y3.toNat < 2^32) :
    (row3 x0 x1 x2 x3 y0 y1 y2 y3).c0.toNat % 2^32 +
        2^32 * (row3 x0 x1 x2 x3 y0 y1 y2 y3).pend =
      (row2 x0 x1 x2 y0 y1 y2 y3).pend + val y0 y1 y2 y3 * x3.toNat :=
  next_nat _ hy0 hy1 hy2 hy3 hx3 (mul_nat hy0 hx3) (mul_nat hy1 hx3) (mul_nat hy2 hx3)
    (mul_nat hy3 hx3)

private theorem total : val x0 x1 x2 x3 * val y0 y1 y2 y3 =
    val y0 y1 y2 y3 * x0.toNat + 2^32 * (val y0 y1 y2 y3 * x1.toNat) +
      2^64 * (val y0 y1 y2 y3 * x2.toNat) + 2^96 * (val y0 y1 y2 y3 * x3.toNat) := by
  unfold val
  ring

variable (hx0 : x0.toNat < 2^32) (hx1 : x1.toNat < 2^32) (hx2 : x2.toNat < 2^32)
  (hx3 : x3.toNat < 2^32) (hy0 : y0.toNat < 2^32) (hy1 : y1.toNat < 2^32)
  (hy2 : y2.toNat < 2^32) (hy3 : y3.toNat < 2^32)
include hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3

/-- Output word `k` of the compiled product is word `k` of the exact product. -/
theorem out_eq (k : ℕ) (hk : k < 8) :
    out x0 x1 x2 x3 y0 y1 y2 y3 k =
      u (Fixed.word (val x0 x1 x2 x3 * val y0 y1 y2 y3) k) := by
  rw [total]
  exact out_words (row0_nat hx0 hy0 hy1 hy2 hy3) (row1_nat hx1 hy0 hy1 hy2 hy3)
    (row2_nat hx2 hy0 hy1 hy2 hy3) (row3_nat hx3 hy0 hy1 hy2 hy3) k hk

/-- The register left by the last shift is the top word of the exact product. -/
theorem top_eq : shrw 64 (row3 x0 x1 x2 x3 y0 y1 y2 y3).c3 32 =
    u (Fixed.word (val x0 x1 x2 x3 * val y0 y1 y2 y3) 7) := by
  rw [total]
  exact top_word (row0_nat hx0 hy0 hy1 hy2 hy3) (row1_nat hx1 hy0 hy1 hy2 hy3)
    (row2_nat hx2 hy0 hy1 hy2 hy3) (row3_nat hx3 hy0 hy1 hy2 hy3)

end Mul

/-! ## The compiled square

White instructions 326 to 395 and gadget instructions 590 to 659. The compiler
reuses each cross product for both of its positions.
-/

namespace Square
variable (a0 a1 a2 a3 : UInt64)

def row0 : Quad := start (a0 * a0) (a1 * a0) (a2 * a0) (a0 * a3)
def row1 : Quad := next (row0 a0 a1 a2 a3) (a1 * a0) (a1 * a1) (a2 * a1) (a1 * a3)
def row2 : Quad := next (row1 a0 a1 a2 a3) (a2 * a0) (a2 * a1) (a2 * a2) (a2 * a3)
def row3 : Quad := next (row2 a0 a1 a2 a3) (a0 * a3) (a1 * a3) (a2 * a3) (a3 * a3)

/-- Output word `k` of the compiled square. -/
def out : ℕ → UInt64 :=
  Product.out (row0 a0 a1 a2 a3) (row1 a0 a1 a2 a3) (row2 a0 a1 a2 a3) (row3 a0 a1 a2 a3)

variable {a0 a1 a2 a3}

private theorem total : val a0 a1 a2 a3 * val a0 a1 a2 a3 =
    val a0 a1 a2 a3 * a0.toNat + 2^32 * (val a0 a1 a2 a3 * a1.toNat) +
      2^64 * (val a0 a1 a2 a3 * a2.toNat) + 2^96 * (val a0 a1 a2 a3 * a3.toNat) := by
  unfold val
  ring

variable (h0 : a0.toNat < 2^32) (h1 : a1.toNat < 2^32) (h2 : a2.toNat < 2^32)
  (h3 : a3.toNat < 2^32)
include h0 h1 h2 h3

theorem row0_nat : (row0 a0 a1 a2 a3).c0.toNat % 2^32 + 2^32 * (row0 a0 a1 a2 a3).pend =
    val a0 a1 a2 a3 * a0.toNat :=
  start_nat h0 h1 h2 h3 h0 (mul_nat h0 h0) (mul_nat h1 h0) (mul_nat h2 h0) (mul_nat' h0 h3)

theorem row1_nat : (row1 a0 a1 a2 a3).c0.toNat % 2^32 + 2^32 * (row1 a0 a1 a2 a3).pend =
    (row0 a0 a1 a2 a3).pend + val a0 a1 a2 a3 * a1.toNat :=
  next_nat _ h0 h1 h2 h3 h1 (mul_nat' h1 h0) (mul_nat h1 h1) (mul_nat h2 h1) (mul_nat' h1 h3)

theorem row2_nat : (row2 a0 a1 a2 a3).c0.toNat % 2^32 + 2^32 * (row2 a0 a1 a2 a3).pend =
    (row1 a0 a1 a2 a3).pend + val a0 a1 a2 a3 * a2.toNat :=
  next_nat _ h0 h1 h2 h3 h2 (mul_nat' h2 h0) (mul_nat' h2 h1) (mul_nat h2 h2) (mul_nat' h2 h3)

theorem row3_nat : (row3 a0 a1 a2 a3).c0.toNat % 2^32 + 2^32 * (row3 a0 a1 a2 a3).pend =
    (row2 a0 a1 a2 a3).pend + val a0 a1 a2 a3 * a3.toNat :=
  next_nat _ h0 h1 h2 h3 h3 (mul_nat h0 h3) (mul_nat h1 h3) (mul_nat h2 h3) (mul_nat h3 h3)

/-- Output word `k` of the compiled square is word `k` of the exact square. -/
theorem out_eq (k : ℕ) (hk : k < 8) :
    out a0 a1 a2 a3 k = u (Fixed.word (val a0 a1 a2 a3 * val a0 a1 a2 a3) k) := by
  rw [total]
  exact out_words (row0_nat h0 h1 h2 h3) (row1_nat h0 h1 h2 h3) (row2_nat h0 h1 h2 h3)
    (row3_nat h0 h1 h2 h3) k hk

/-- The register left by the last shift is the top word of the exact square. -/
theorem top_eq : shrw 64 (row3 a0 a1 a2 a3).c3 32 =
    u (Fixed.word (val a0 a1 a2 a3 * val a0 a1 a2 a3) 7) := by
  rw [total]
  exact top_word (row0_nat h0 h1 h2 h3) (row1_nat h0 h1 h2 h3) (row2_nat h0 h1 h2 h3)
    (row3_nat h0 h1 h2 h3)

end Square

/-! ## Limbs taken from two 64-bit registers -/

/-- The compiled square of the 128-bit value in registers `l` and `h`. -/
theorem Square.halves (l h : UInt64) (k : ℕ) (hk : k < 8) :
    Square.out (l &&& 4294967295) (shrw 64 l 32) (h &&& 4294967295) (shrw 64 h 32) k =
      u (Fixed.word ((l.toNat + 2^64 * h.toNat) * (l.toNat + 2^64 * h.toNat)) k) := by
  rw [Square.out_eq (and_lt l) (shr_lt l) (and_lt h) (shr_lt h) k hk,val_halves]

/-- The compiled product of the 128-bit values in registers `xl xh` and `yl yh`. -/
theorem Mul.halves (xl xh yl yh : UInt64) (k : ℕ) (hk : k < 8) :
    Mul.out (xl &&& 4294967295) (shrw 64 xl 32) (xh &&& 4294967295) (shrw 64 xh 32)
        (yl &&& 4294967295) (shrw 64 yl 32) (yh &&& 4294967295) (shrw 64 yh 32) k =
      u (Fixed.word ((xl.toNat + 2^64 * xh.toNat) * (yl.toNat + 2^64 * yh.toNat)) k) := by
  rw [Mul.out_eq (and_lt xl) (shr_lt xl) (and_lt xh) (shr_lt xh) (and_lt yl) (shr_lt yl)
    (and_lt yh) (shr_lt yh) k hk,val_halves,val_halves]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Product
