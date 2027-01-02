import SigabaNeoStd.Lattices.GPU.Runtime.Operator
import SigabaNeoStd.Lattices.GPU.Runtime.ScalarGates
import SigabaNeoStd.Lattices.GPU.Runtime.MatrixMul
import SigabaNeoStd.Lattices.GPU.Runtime.Permutation
import SigabaNeoStd.Crypto.DLog

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Network NatWire

namespace MatrixMul

variable {C : Context}

private def accumulateWire (p : ℕ) (negative : Bool) (a b : NatWire C) :=
  if negative then ((a.add (lit p)).sub b).rem p else (a.add b).rem p

private theorem acc_eq (p : ℕ) (neg : Bool) (a b : NatWire C) (r : C.Input) :
    (accumulateWire p neg a b).read r = accumulate p neg (a.read r) (b.read r) := by
  cases neg <;> simp [accumulateWire,accumulate]

/-- One bank entry per term, output column, limb and input coefficient.
A compact word shared by several limbs has one reduction for each limb.
Neither the output row nor the convolution offset appears in this bank. -/
private def positions (v : Input) := v.terms*v.s.cols*v.s.limbs*v.s.degree

private def address (v : Input) (i k j : ℕ) :=
  (Dense.column v i k*v.s.limbs + v.s.limb i)*v.s.degree + Dense.iy v i j

private def source (d : Dense) (v : Input) (p : ℕ) :=
  if d.compact && !d.perLimb then
    p/v.s.degree/v.s.limbs*v.s.degree+p%v.s.degree
  else p

private def lhsWire (v : Input) (x : Bus C) (p : ℕ) :=
  narrowFactor (v.s.q p) (load x v.s.width p)

private def rhsWire (d : Dense) (v : Input) (y : Bus C) (p : ℕ) :=
  let a := load y (if d.compact then 8 else v.s.width) (source d v p)
  if d.compact then signed a (v.s.q p) else narrowFactor (v.s.q p) a

def rhsBank (d : Dense) (v : Input) (y : Bus C) :=
  ports 8 (positions v) (rhsWire d v y)

theorem rhsBank_work (d : Dense) (v : Input) (y : Bus C) :
    (rhsBank d v y).net.schedule.count =
      ∑ p ∈ Finset.range (positions v), (rhsWire d v y p).wire.net.schedule.count :=
  ports_work ..

private theorem location (v : Input) (l i j : ℕ) :
    l*v.s.stride + (v.start i+j) = (l*v.s.limbs + v.s.limb i)*v.s.degree+j := by
  have e := Nat.div_add_mod' (v.slot i) v.s.degree
  have q : v.slot i/v.s.degree = v.s.limb i := Nat.mod_mul_right_div_self ..
  rw [Valid.slot_eq,q] at e
  have start : v.start i = v.s.limb i*v.s.degree := by unfold Input.start; omega
  rw [start,Shape.stride]
  ring

private theorem place_q {v : Input} (h : v.s.Valid) (l i j : ℕ) (hj : j < v.s.degree) :
    v.s.q ((l*v.s.limbs+v.s.limb i)*v.s.degree+j) = v.s.q i := by
  rw [Shape.q,Shape.limb,Coord.packedDiv _ hj,Coord.packedMod _ (h.limb i)]
  rfl

private theorem source_eq {v : Input} {d : Dense} (h : Valid v (.dense d)) (i k j : ℕ)
    (hj : j < d.length v) : source d v (address v i k j) = d.rhs v i k j := by
  have y := Dense.iy_lt h i hj
  unfold source address Dense.rhs
  split
  · rw [Coord.packedDiv _ y,Coord.packedDiv _ (h.shape.limb i),Coord.packedMod _ y]
  · exact (location ..).symm

/-- After the input reductions, both multiplier inputs need just the bits
of the largest possible residue. -/
private def factor (v : Input) (x : Bus C) (i p : ℕ) :=
  (x p).clip (residueBits (v.s.q i))

private theorem factor_eq {D : Context} {v : Input} {n : ℕ} (h : v.s.Valid)
    (s : D.Input) (r : C.Input) (f : Bus C) (z : Word D (8*(8*n)))
    (hz : z.bits s = (ports 8 n f).bits r) (i p a : ℕ) (hp : p < n)
    (e : (f p).read r % v.s.q i = a % v.s.q i)
    (fit : (f p).read r < 2^residueBits (v.s.q i)) :
    (factor v (lane 8 z) i p).read s % v.s.q i = a % v.s.q i := by
  have lim : residueBits (v.s.q i) ≤ 64 := by
    have hn := (h.moduli _ (h.limb i)).1
    change 2 ≤ v.s.q i at hn
    have bound := (h.q i).2
    exact (Nat.log2_lt (by omega : v.s.q i-1 ≠ 0)).mpr (by omega)
  have small := fit.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) lim)
  rw [factor,read_clip,read_lane,hz,ports_at _ _ _ hp,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt fit,e]

private def inner (d : Dense) (v : Input) (x y : Bus C) (i k : ℕ) (a : NatWire C) :
    ℕ → NatWire C
  | 0 => a
  | j+1 =>
    let l := factor v x i (d.lhs v i k j)
    let b := factor v y i (address v i k j)
    accumulateWire (v.s.q i) (decide (v.s.j i < j)) (inner d v x y i k a j)
      ((b.mul l).rem (v.s.q i))

private def dense (d : Dense) (v : Input) (x y : Bus C) (i : ℕ) : ℕ → NatWire C
  | 0 => lit 0
  | k+1 => inner d v x y i k (dense d v x y i k) (d.length v)

private theorem dense_eq (d : Dense) (v : Input) (xs ys : Words)
    (x y : Bus C) (i : ℕ) (r : C.Input)
    (hx : ∀ k < v.terms, ∀ j < d.length v,
      (factor v x i (d.lhs v i k j)).read r % v.s.q i =
        d.left {v with x := xs, y := ys} i k j % v.s.q i)
    (hy : ∀ k < v.terms, ∀ j < d.length v,
      (factor v y i (address v i k j)).read r % v.s.q i =
        d.right {v with x := xs, y := ys} i k j % v.s.q i)
    (k : ℕ) (hk : k ≤ v.terms) :
    (dense d v x y i k).read r = d.acc {v with x := xs, y := ys} i k := by
  induction k with
  | zero => exact read_lit ..
  | succ k ih =>
    rw [dense,Dense.acc]
    have eq (j : ℕ) (hj : j ≤ d.length v) :
        (inner d v x y i k (dense d v x y i k) j).read r =
        d.inner {v with x := xs, y := ys} i k (d.acc {v with x := xs, y := ys} i k) j := by
      induction j with
      | zero => exact ih (by omega)
      | succ j step =>
        rw [inner,acc_eq,step (by omega),read_rem,read_mul,Nat.mul_mod,hx k hk j hj,hy k hk j hj,
          ← Nat.mul_mod]
        rfl
    exact eq _ le_rfl

private def strided (d : Strided) (v : Input) (x y : Bus C) (i : ℕ) : ℕ → NatWire C
  | 0 => lit 0
  | k+1 =>
    let l := load x v.s.width (d.leftBase v i+Strided.slot v i k)
    let b := load y 8 (d.rightBase v i+k)
    accumulateWire (v.s.q i) (Strided.negative v i k) (strided d v x y i k)
      ((b.mul l).rem (v.s.q i))

private theorem strided_eq (d : Strided) (v : Input) (x y : Bus C) (i k : ℕ) (r : C.Input) :
    (strided d v x y i k).read r = d.acc {v with x := values x r, y := values y r} i k := by
  induction k with
  | zero => exact read_lit ..
  | succ k ih =>
    rw [strided,acc_eq,ih,read_rem,read_mul,read_load,read_load,Strided.acc]
    rfl

private def gadget (d : Gadget) (v : Input) (x y : Bus C) (i : ℕ) :=
  let side := (load x 8 0).rem 2
  let msg := (load y 8 (Gadget.msgIndex v i)).rem 2
  let skip := (msg.eq (lit 1)).inv.or ((lit (Gadget.groupIndex v i%2)).eq side)
  let zero := (side.eq (lit 0)).and (.lit (decide (v.s.j i ≠ 0)))
  let hit := decide (Gadget.tower v i%v.s.limbs = v.s.limb i)
  let c := DLog.powMod (d.root v i) (Gadget.digit v i) (v.s.q i)
  mux (skip.or zero) (lit 0) (lit (if hit then c else 0))

private theorem gadget_eq (d : Gadget) (v : Input) (x y : Bus C) (i : ℕ) (r : C.Input) :
    (gadget d v x y i).read r =
      d.value {v with x := values x r, y := values y r} i := by
  let a := {v with x := values x r, y := values y r}
  simp only [gadget,read_mux,Flag.test_or,Flag.test_inv,Flag.test_and,Flag.test_lit,
    test_eq,read_rem,read_load,read_lit,DLog.powMod_eq,decide_not]
  change (if (d.skip a i || (decide (d.side a = 0) && decide (a.s.j i ≠ 0))) then 0 else
    if decide (Gadget.tower a i%a.s.limbs = a.s.limb i) then
      d.root a i ^ Gadget.digit a i % a.s.q i else 0) = d.value a i
  simp only [Gadget.value,Gadget.active,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> simp_all

def operator (v : Input) (f : Form) : Operator 2 where
  name := ⟨"MatrixMul",by decide⟩
  image := matrixMulArt
  apply x y :=
    let u := {v with x := x, y := y}
    ⟨u.call f,value u f,0⟩
  gates x y :=
    match f with
    | .dense d =>
      (ports 8 (v.left f).count (lhsWire v x)).share (rhsBank d v y) fun a b ↦
        reply v.s.width v.s.count fun i ↦ dense d v (lane 8 a) (lane 8 b) i v.terms
    | .strided d => reply v.s.width v.s.count fun i ↦ strided d v x y i v.terms
    | .gadget d => reply v.s.width v.s.count (gadget d v x y)

theorem computes (v : Input) (f : Form) (h : Valid v f) : (operator v f).Computes := by
  intro C x y r
  cases f with
  | dense d =>
    apply Word.share_eq
    intro D s a b ha hb
    apply Network.output_eq
    intro i hi
    refine dense_eq d v (values x r) (values y r) (lane 8 a) (lane 8 b) i s
      ?_ ?_ v.terms le_rfl
    · intro k hk j hj
      have q : v.s.q (d.lhs v i k j) = v.s.q i := by
        rw [Dense.lhs,location,place_q h.shape _ _ _ (Dense.ix_lt h i hj)]
      apply factor_eq h.shape s r _ a ha _ _ _ (Dense.lhs_lt h hi hk hj)
      · rw [lhsWire,q,narrow_mod,read_load]
        rfl
      · rw [lhsWire,q]
        exact narrow_lt (h.shape.q i).1 _ _
    · intro k hk j hj
      have lt : address v i k j < positions v :=
        Coord.pack (Coord.pack (Coord.pack hk (h.col i)) (h.shape.limb i)) (Dense.iy_lt h i hj)
      have q := place_q h.shape (Dense.column v i k) i _ (Dense.iy_lt h i hj)
      change v.s.q (address v i k j) = v.s.q i at q
      apply factor_eq h.shape s r (rhsWire d v y) b hb _ _ _ lt
      · rw [rhsWire,source_eq h i k j hj,q,Dense.right]
        generalize ha' : load y (if d.compact then 8 else v.s.width) (d.rhs v i k j) = raw
        have e : raw.read r = d.raw {v with x := values x r, y := values y r} i k j := by
          rw [← ha',read_load]
          rfl
        split
        · rw [read_signed,e]
        · rw [narrow_mod,e]
      · rw [rhsWire,q]
        split
        · rw [read_signed]
          exact fitsResidue (Reduction.signed_lt (h.shape.q i).1 _)
        · exact narrow_lt (h.shape.q i).1 _ _
  | strided d =>
    apply Network.output_eq
    intro i _
    exact strided_eq d v x y i v.terms r
  | gadget d =>
    apply Network.output_eq
    intro i _
    exact gadget_eq d v x y i r

theorem kernel_correct (v : Input) (f : Form) (h : Valid v f) (fit : (v.call f).Fits) :
    (operator v f).kernel.Correct (operator v f).circuit .interleaved := by
  apply Operator.certify _ fit rfl (computes v f h)
  · intro x y
    simp only [Operator.sizes,Prod.mk.injEq]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    funext i
    cases f <;> fin_cases i <;> rfl
  · intro x y hf
    cases f <;> exact correct {v with x := x, y := y} _
      ⟨h.shape,h.terms,h.limitTerms,h.left,h.right,h.strides⟩ hf

end MatrixMul

end SigabaNeo.Lattices.GPU.Runtime
