import SigabaNeoStd.Lattices.GPU.Runtime.Packed

namespace SigabaNeo.Lattices.GPU.Runtime.Pack
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4800000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

/-! Both input representations traverse the digits from high to low.
The loop invariant retains the same residue and the same remaining count. -/
def done (v : Input) (L : PtxHeapLayout 1 1) (i x : ℕ) :=
  point 126 ([(74,x),(60,v.s.limb i)] ++ v.regs L i)

def more (v : Input) (L : PtxHeapLayout 1 1) (i b x : ℕ) :=
  let common := [(65,L.inAddrs 0),(63,v.s.q i%B),(60,v.s.limb i)] ++ v.regs L i
  if v.packed then point 75 ([(74,x),(75,b),(73,v.start i+(b-1))] ++ common)
  else point 107 ([(74,x),(101,b),(100,plus (v.start i) (B-1))] ++ common)

def head (v : Input) (L : PtxHeapLayout 1 1) (i b x : ℕ) :=
  if b = 0 then done v L i x else more v L i b x

theorem beginBits (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) :
    Through P t R W M ((v.cycle L).body i) M (head v L i v.bits 0) := by
  have u := source (d.io t) r
  have a : v.call.params = v.s.params v.args := rfl
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have q := u.modulus a h.shape b
  have limb := congrArg some (Regs.limb h.shape b)
  have nz := Nat.ne_of_gt h.bits
  rw [head,ite_eq_right nz]
  cases p : v.packed
  · have unpacked := congrArg some ((flag v.packed).trans (decide_eq_true p))
    have base := congrArg some (start_eq h hi)
    simp only [more,p,Bool.false_eq_true,ite_false]
    refine through (path:=.block 26 [.load (v.s.q i%B),.load (L.inAddrs 0)] (.branch true
      (.block 7 [] .stop))) (d.code t) ?_
    exact path%[22,q,u.input 0,2,unpacked,7,rfl,rfl,rfl,rfl,base,rfl,rfl,limb,kept% 18]
  · have packed := congrArg some ((flag v.packed).trans (decide_eq_false (by simp [p])))
    have base := congrArg some (packed_eq h hi)
    simp only [more,p,ite_true]
    refine through (path:=.block 26 [.load (v.s.q i%B),.load (L.inAddrs 0)] (.branch false
      (.block 9 [] .stop))) (d.code t) ?_
    exact path%[22,q,u.input 0,2,packed,9,rfl,rfl,rfl,rfl,base,rfl,rfl,limb,kept% 18]

private theorem readByte {k j : ℕ} {e : Env Reg Loc}
    (u : Source v.call L e M R) (hk : k < v.data.count) (eq : j = k) :
    Load e R M (.sp .global) 1 (offset (plus (L.inAddrs 0) j) 0) (v.data.get k) := by
  subst j
  apply move (u.read (v:=v.data) 0 rfl hk (.inl rfl))
  change _ = (L.inAddrs 0+1*k)%B
  rw [offset_eq,plus_eq,Nat.add_zero,Nat.mod_mod,one_mul]

def next (v : Input) (i b x : ℕ) := (2*x+v.digit i b)%v.s.q i

theorem single (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (hb : b < v.bits) (hx : x < v.s.q i) :
    Through P t R W M (head v L i (b+1) x) M (head v L i b (next v i b x)) := by
  have u := source (d.io t) r
  have bound := h.bound hi hb
  have below := bound.trans h.total
  have sm : b+1 < B := Nat.lt_of_le_of_lt hb h.small
  have count := dec sm
  have step := congrArg some count
  have compute : appendBit x (v.digit i b) (v.s.q i%B) = next v i b x :=
    appendBit_eq hx ((digit_lt v i b).trans_le (h.lt i)) (h.shape.q i).2
  rw [head,ite_eq_right (Nat.succ_ne_zero b)]
  cases p : v.packed
  · have lim : v.start i+b < v.data.count := by simpa [Input.data,p] using bound
    have addr : plus (plus (v.start i) (B-1)) (b+1) = v.start i+b := by
      rw [plus_eq,plus_eq,Nat.mod_add_mod];unfold base;omega
    have read := readByte u lim addr
    have val := congrArg some (show appendBit x (mask (v.data.get (v.start i+b)) 1)
        (v.s.q i%B) = next v i b x by
      rw [show mask (v.data.get (v.start i+b)) 1 = v.digit i b by
        simp only [Input.digit,p,Bool.false_eq_true,ite_false]
        exact mask_eq _ (show 1 ≤ 64 by decide)]
      exact compute)
    have test : IntOp.taken (AluOp.apply (.setp .ne 64 true) [plus (b+1) (B-1),0]) =
        decide (b ≠ 0) := by rw [count,nonzero (show b < B by omega)]
    by_cases z : b = 0
    · have stop := congrArg some (test.trans (decide_eq_false (not_not.mpr z)))
      simp only [more,head,p,Bool.false_eq_true,ite_false,ite_eq_left z]
      refine through (path:=.block 18 [.load (v.data.get (v.start i+b))] (.branch false
        .stop)) (d.code t) ?_
      exact path%[2,read,15,stop,rfl,rfl,val,kept% 19]
    · have go := congrArg some (test.trans (decide_eq_true z))
      simp only [more,head,p,Bool.false_eq_true,ite_false,ite_eq_right z]
      refine through (path:=.block 18 [.load (v.data.get (v.start i+b))] (.branch true
        .stop)) (d.code t) ?_
      exact path%[2,read,15,go,rfl,rfl,val,step,kept% 22]
  · have lim : (v.start i+b)/8 < v.data.count := by
      simp only [Input.data,p,ite_true];omega
    have read := readByte u lim (shr_eq below (show 3 ≤ 64 by decide))
    have val := congrArg some (show appendBit x
        (bitIn (v.data.get ((v.start i+b)/8)) (v.start i+b))
        (v.s.q i%B) = next v i b x by
      rw [bitIn_eq (v.data.fits _) below]
      simp only [Input.digit,p,ite_true] at compute
      exact compute)
    have test : IntOp.taken (AluOp.apply (.setp .eq 64 true) [plus (b+1) (B-1),0]) =
        decide (b = 0) := by rw [count,zero64 (show b < B by omega)]
    by_cases z : b = 0
    · have stop := congrArg some (test.trans (decide_eq_true z))
      simp only [more,head,p,ite_true,ite_eq_left z,Nat.add_sub_cancel]
      refine through (path:=.block 23 [.load (v.data.get ((v.start i+b)/8))] (.branch true
        .stop)) (d.code t) ?_
      exact path%[2,read,20,stop,rfl,rfl,val,kept% 19]
    · have go := congrArg some (test.trans (decide_eq_false z))
      have prev := congrArg some (show plus (v.start i+b) (B-1) = v.start i+(b-1) by
        rw [plus_eq];unfold base;omega)
      simp only [more,head,p,ite_true,ite_eq_right z,Nat.add_sub_cancel]
      refine through (path:=.block 23 [.load (v.data.get ((v.start i+b)/8))] (.branch false
        (.branch true .stop))) (d.code t) ?_
      exact path%[2,read,20,go,rfl,rfl,rfl,val,step,prev,kept% 21]

theorem loop (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (hb : b ≤ v.bits) (hx : x < v.s.q i) :
    Through P t R W M (head v L i b x) M (done v L i (accumulate v i b x)) := by
  induction b generalizing x with
  | zero =>
    simp only [head,ite_true,accumulate,Digits.pack,Finset.range_zero,Finset.sum_empty,pow_zero,
      mul_one,add_zero,Nat.mod_eq_of_lt hx]
    refine through (path:=.stop) (d.code t) ?_
    exact path%[rfl,rfl,kept% 20]
  | succ b ih =>
    have q := (h.shape.q i).1
    have l : next v i b x < v.s.q i := Nat.mod_lt _ q
    rw [← consume]
    exact (single h d hi r hb hx).chain (ih (Nat.le_of_succ_le hb) l)

end SigabaNeo.Lattices.GPU.Runtime.Pack
