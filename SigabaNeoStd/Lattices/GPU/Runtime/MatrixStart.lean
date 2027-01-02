import SigabaNeoStd.Lattices.GPU.Runtime.MatrixArgs

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5600000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)

variable {v : Input} {f : Form} {P : Machine (v.call f).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {t : (v.call f).Id}

/-- Common argument load and runtime mode dispatch. -/
theorem select (h : Valid v f) (d : Device (v.call f) P L code)
    (r : Accesses P.init P.init R) :
    Through P t R W P.init ((v.call f).start t) P.init (v.selected L f t) := by
  have u := source (d.io t) r
  have args : (v.call f).params = v.s.params (v.args f) := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have ic := u.header (j:=5) args rfl (inverse_lt v.s.cols)
  have idg := u.header (j:=6) args rfl (inverse_lt v.s.degree)
  have il := u.header (j:=7) args rfl (inverse_lt v.s.limbs)
  have isx := u.header (j:=8) args rfl (inverse_lt v.s.stride)
  have terms := u.byScale (j:=0) args rfl h.limitTerms
  have lim : f.tag < B := by cases f <;> simp only [Form.tag] <;> first | exact bool_lt _ | decide
  have tag := u.byScale (j:=1) args rfl lim
  have stride := congrArg some (Regs.stride h.shape)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,.load v.s.rows,
     .load v.s.cols,.load (inverse v.s.cols),.load (inverse v.s.degree),.load (inverse v.s.limbs),
     .load v.s.limbs,.load v.s.degree,.load (inverse v.s.stride),.load v.s.width,
     .load v.terms,.load f.tag]
  have eq : IntOp.taken (AluOp.apply (.setp .eq 64 true) [f.tag,2]) = decide (f.tag = 2) := by
    rw [eq64 lim (by decide),IntOp.taken_bit]
  have ne : IntOp.taken (AluOp.apply (.setp .ne 64 true) [f.tag,3]) = decide (f.tag ≠ 3) := by
    rw [ne64 lim (by decide),IntOp.taken_bit]
  cases f with
  | dense b =>
    have lo : b.convolution.toNat < 2 := by cases b.convolution <;> decide
    have a := congrArg some (eq.trans (decide_eq_false (by simp only [Form.tag];omega)))
    have c := congrArg some (ne.trans (decide_eq_true (by simp only [Form.tag];omega)))
    refine through (path:=.block 23 reads (.branch false (.block 1 [] (.branch true
      .stop)))) (d.code t) ?_
    exact path%[p0,p1,p2,2,rows,cols,ic,idg,il,limbs,degree,1,isx,word,4,terms,tag,2,a,1,c,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,stride,kept% 5]
  | strided b =>
    have a := congrArg some (eq.trans (decide_eq_true rfl))
    refine through (path:=.block 23 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,2,rows,cols,ic,idg,il,limbs,degree,1,isx,word,4,terms,tag,2,a,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,stride,kept% 5]
  | gadget b =>
    have a := congrArg some (eq.trans (decide_eq_false (by simp [Form.tag])))
    have c := congrArg some (ne.trans (decide_eq_false (by simp [Form.tag])))
    refine through (path:=.block 23 reads (.branch false (.block 1 [] (.branch false
      .stop)))) (d.code t) ?_
    exact path%[p0,p1,p2,2,rows,cols,ic,idg,il,limbs,degree,1,isx,word,4,terms,tag,2,a,1,c,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,stride,kept% 5]

/-- No arithmetic hypothesis on a machine result is needed at the boundary. -/
theorem launch (v : Input) (f : Form) (h : Valid v f) (fit : (v.call f).Fits)
    (value : ℕ → ℕ) (cycle : PtxHeapLayout 2 1 → Cycle)
    (ok : ∀ L, (cycle L).Valid (v.call f) code)
    (boot : ∀ {P : Machine (v.call f).Id} {L : PtxHeapLayout 2 1}, Device (v.call f) P L code →
      ∀ t R W, Accesses P.init P.init R →
        Through P t R W P.init (v.selected L f t) P.init
          ((cycle L).head (v.call f) ((v.call f).index t)))
    (body : ∀ {P : Machine (v.call f).Id} {L : PtxHeapLayout 2 1}, Device (v.call f) P L code →
      ∀ t i, i < v.s.count → ∀ M R W, Accesses P.init M R →
        (∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) →
        Through P t R W M ((cycle L).body i) (Word.put M 6 (v.s.width*i) v.s.width (value i))
          ((cycle L).test (v.call f) (plus i (v.call f).step))) :
    (v.call f).Correct matrixMulArt value := by
  refine Invocation.certify (ntt:=false) matrixMul_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fit ?_
  intro P L d
  exact Cycle.linear d rfl (ok L) h.pos h.limit rfl (fun _ _ => rfl)
    (fun t R W r => (select h d r).chain (boot d t R W r)) (body d)

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul
