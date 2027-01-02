import SigabaNeoStd.Lattices.GPU.Runtime.AutomorphismArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Automorphism
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4800000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

/-! Euclidean algorithm with PTX's 32-bit shortcut when both high halves
are zero. The zero divisor path branches before either remainder. -/
open IntOp
variable {a y : ℕ}
def gcdState (v : Input) (L : PtxHeapLayout 2 1) (t : v.call.Id) (a y : ℕ) :=
  let rs := (24,a)::v.initial L t
  if y = 0 then point 36 rs else point 22 ((23,y)::rs)

def checked (v : Input) (L : PtxHeapLayout 2 1) (t : v.call.Id) :=
  point (if v.gcd = 1 then 40 else 296) ((33,L.outViewsDescAddr)::v.initial L t)

theorem load (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init (gcdState v L t v.s.period v.k) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have p5 := r.get (d.io t).status
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have idg := u.header (j:=6) args rfl (inverse_lt v.s.degree)
  have il := u.header (j:=7) args rfl (inverse_lt v.s.limbs)
  have read := u.readAt (v:=v.data) 0 rfl (i:=0) (show 0 < 1 by decide) (j:=3) rfl (by decide)
  have read := move read (show offset (L.inAddrs 0) 0 = IntOp.ptr (L.inAddrs 0) 0 3 by
    rw [offset_eq,Regs.ptr_eq,Nat.zero_mul])
  have period := congrArg some h.shape.shift
  rw [gcdState]
  split
  · rename_i z
    have take := congrArg some ((zero64 (k_lt v)).trans (decide_eq_true z))
    refine through (path:=
      .block 21 [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,.load L.statusAddr,.load v.s.rows,.load v.s.cols,.load (inverse v.s.degree),.load (inverse v.s.limbs),.load v.s.limbs,.load v.s.degree,.load v.s.width,.load (L.inAddrs 0),.load v.k]
      (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,p5,1,rows,cols,idg,il,limbs,degree,1,word,1,u.input 0,2,read,3,take,rfl,
      rfl,period,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,period,rfl,
      True.intro]
  · rename_i z
    have take := congrArg some ((zero64 (k_lt v)).trans (decide_eq_false z))
    refine through (path:=
      .block 21 [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,.load L.statusAddr,.load v.s.rows,.load v.s.cols,.load (inverse v.s.degree),.load (inverse v.s.limbs),.load v.s.limbs,.load v.s.degree,.load v.s.width,.load (L.inAddrs 0),.load v.k]
      (.branch false .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,p5,1,rows,cols,idg,il,limbs,degree,1,word,1,u.input 0,2,read,3,take,rfl,
      rfl,rfl,period,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,period,rfl,
      True.intro]

def remainder (v : Input) (L : PtxHeapLayout 2 1) (t : v.call.Id) (a y : ℕ) :=
  point 33 ([(23,a%y),(25,y)] ++ v.initial L t)

theorem reduce (d : Device v.call P L code) (ha : a < B) (hy : y < B) (pos : 0 < y) :
    Through P t R W M (gcdState v L t a y) M (remainder v L t a y) := by
  have b := Nat.or_lt_two_pow ha hy
  have test := highWord_test b
  have raw : AluOp.apply (.or 64) [a,y] = a ||| y := Nat.mod_eq_of_lt b
  rw [← raw] at test
  simp only [gcdState,ite_eq_right pos.ne']
  by_cases z : AluOp.apply (.or 64) [a,y] < 2^32
  · have take := congrArg some (test.trans (decide_eq_true z))
    rw [raw] at z
    have a32 := Nat.left_le_or.trans_lt z
    have y32 := Nat.right_le_or.trans_lt z
    have rem := exact_rem32 (narrow a) pos y32
    have result := congrArg some (rem32_eq a32 y32)
    refine through (path:=.block 4 [] (.branch true (.block 4 [] .stop))) (d.code t) ?_
    exact path%[4,take,2,rem,1,rfl,rfl,result,kept% 19]
  · have take := congrArg some (test.trans (decide_eq_false z))
    have rem := exact_rem 64 a pos hy
    have result := congrArg some (remU_eq ha hy)
    refine through (path:=.block 4 [] (.branch false (.block 1 [] (.branch true
      .stop)))) (d.code t) ?_
    exact path%[4,take,rem,rfl,rfl,rfl,result,kept% 19]

theorem iterate (d : Device v.call P L code) (ha : a < B) (hy : y < B) :
    Through P t R W M (gcdState v L t a y) M (gcdState v L t (Nat.gcd y a) 0) := by
  induction y using Nat.strong_induction_on generalizing a with
  | ind y ih =>
    by_cases zero : y = 0
    · rw [zero,Nat.gcd_zero_left];exact fun s live => ⟨s,Segment.refl,live⟩
    have lt := Nat.mod_lt a (Nat.pos_of_ne_zero zero)
    rw [Nat.gcd_rec]
    refine (reduce d ha hy (Nat.pos_of_ne_zero zero)).chain
      (Through.chain ?_ (ih (a%y) lt hy (lt.trans hy)))
    have cmp := nonzero (lt.trans hy)
    rw [gcdState]
    split
    · rename_i z
      have take := congrArg some (cmp.trans (decide_eq_false (not_not.mpr z)))
      refine through (path:=.block 2 [] (.branch false .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,kept% 19]
    · rename_i z
      have take := congrArg some (cmp.trans (decide_eq_true z))
      refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,kept% 20]

theorem check (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init (checked v L t) := by
  refine (load h d r).chain ((iterate d h.shape.period.2 (k_lt v)).chain ?_)
  have b : v.gcd < B :=
    (Nat.le_of_dvd h.shape.period.1 (Nat.gcd_dvd_right ..)).trans_lt h.shape.period.2
  have cmp := congrArg IntOp.taken (Reduction.eq64 b (show 1 < B by decide))
  rw [taken_bit] at cmp
  simp only [gcdState,ite_true,checked]
  split
  · rename_i z
    have take := congrArg some (cmp.trans (decide_eq_true z))
    refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
    exact path%[2,take,rfl,rfl,kept% 19]
  · rename_i z
    have take := congrArg some (cmp.trans (decide_eq_false z))
    refine through (path:=.block 2 [] (.branch false (.branch true .stop))) (d.code t) ?_
    exact path%[2,take,rfl,rfl,rfl,kept% 19]

end SigabaNeo.Lattices.GPU.Runtime.Automorphism
