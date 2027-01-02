import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Multiply

/-! # Independence of every tile of the raw matrix grid -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Multiply.Part

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


variable {q : Multiply} {u : Buffers} {i r : ℕ} {B : Bank} {l : Loc}

theorem reads (h : q.Part u i r) (c : (q.plan u i r).Index)
    (x : (q.job u i r B c).reads (q.plan u i r) c l) :
    let z := (q.plan u i r).z c
    inside (q.left z) (q.x z).len l ∨ inside (q.right z) (q.y z).len l ∨
    (q.acc = true ∧ inside (q.plus z).base (q.plus z).len l) := by
  let b := q.plan u i r
  let z := b.z c
  have row : b.row c < q.rows := h.valid.row_lt c
  have col : b.col c < q.cols := h.valid.col_lt c
  rcases x with ⟨j,hj,⟨a,ha,d|d⟩|⟨acc,d⟩⟩
  · exact .inl (Operand.spot_in (a:=q.x z) (B:=B) row ha (coeff_lt c hj) d)
  · exact .inr (.inl (Operand.spot_in (a:=q.y z) (B:=B) ha col (coeff_lt c hj) d))
  · exact .inr (.inr ⟨acc,Operand.spot_in (a:=q.plus z) (B:=B) row col (coeff_lt c hj) d⟩)

theorem rowDestination (h : q.Part u i r) (c : (q.plan u i r).Index)
    (x : (q.job u i r B c).dest (q.plan u i r) c l) :
    let b := q.plan u i r
    inside (add (q.dst (b.z c)) (q.stride*b.poly c)) (q.w*q.n) l := by
  let b := q.plan u i r
  have a : b.start c < q.n := h.start_lt c
  have e : b.start c+b.extent c ≤ q.n := by
    change b.start c+min 64 (q.n-b.start c) ≤ q.n
    omega
  have y : inside (q.output (b.z c) (b.poly c) (b.start c)) (q.w*b.extent c) l :=
    inside.ofRegion x
  exact y.offset (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left q.w e)

theorem destination (h : q.Part u i r) (c : (q.plan u i r).Index)
    (x : (q.job u i r B c).dest (q.plan u i r) c l) :
    inside (q.dst ((q.plan u i r).z c)) q.outLen l :=
  (h.rowDestination c x).offset (within_extent (h.valid.poly_lt c) ..)

theorem coord {b : Product.Plan} (c k : b.Index)
    (z : b.z c = b.z k) (poly : b.poly c = b.poly k) (x : b.x c = b.x k) : c = k := by
  have y : c.val/b.tiles%b.chunk = k.val/b.tiles%b.chunk := Nat.add_right_cancel poly
  have e : c.val/b.tiles/b.chunk = k.val/b.tiles/b.chunk := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
    exact z
  have d : c.val/b.tiles = k.val/b.tiles := by
    exact (Nat.div_add_mod _ b.chunk).symm.trans <|
      (congrArg₂ (· + ·) (congrArg (b.chunk * ·) e) y).trans (Nat.div_add_mod _ _)
  exact Fin.ext <| (Nat.div_add_mod _ b.tiles).symm.trans <|
    (congrArg₂ (· + ·) (congrArg (b.tiles * ·) d) x).trans (Nat.div_add_mod _ _)

theorem cell (c : (q.plan u i r).Index) (j : ℕ) :
    let b := q.plan u i r
    ((q.job u i r B c).output.cell q.w j) =
      (add (q.dst (b.z c)) (q.stride*b.poly c)).cell q.w (b.coeff c j) := by
  simp only [job,output,add,Span.cell,Product.Plan.coeff,Nat.mul_add,Nat.add_assoc]

theorem independent (h : q.Part u i r) : Product.Separate (q.plan u i r) (q.job u i r B) := by
  constructor
  · intro c k l w a
    obtain ⟨g,f,r⟩ := h.toValid.separate _ (h.zlt c) _ (h.zlt k)
    have y := h.destination c w
    rcases h.reads k a with x|x|⟨e,x⟩
    · exact g.exclude y x
    · exact f.exclude y x
    · exact (r e).exclude y x
  · intro c k l w a
    let b := q.plan u i r
    have z : b.z c = b.z k := by
      by_contra ne
      exact (h.distinct _ (h.zlt c) _ (h.zlt k) ne).exclude
        (h.destination c w) (h.destination k a)
    have left := h.rowDestination c w
    have right := h.rowDestination k a
    dsimp only at left right
    rw [show (q.plan u i r).z c = _ from z] at left
    have poly : b.poly c = b.poly k :=
      extent_distinct (h.dst _ (h.zlt k)).step left right
    apply coord c k z poly
    obtain ⟨v,hv,cv⟩ := w
    obtain ⟨t,ht,kt⟩ := a
    have xc := (congrFun (cell (B:=B) c v) l).mp cv
    have xk := (congrFun (cell (B:=B) k t) l).mp kt
    change (add (q.dst (b.z c)) (q.stride*b.poly c)).cell q.w (b.coeff c v) l at xc
    rw [z,poly] at xc
    have e : 64*b.x c+v = 64*b.x k+t := Span.unique xc xk
    exact (Coordinates.split_eq (hv.trans_le (min_le_left ..)) (ht.trans_le (min_le_left ..)) e).1

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Multiply.Part
