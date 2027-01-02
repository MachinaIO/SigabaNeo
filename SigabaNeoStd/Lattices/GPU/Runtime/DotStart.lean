import SigabaNeoStd.Lattices.GPU.Runtime.DotArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Dot
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

variable {k : ℕ}

def running (v : Input) (L : PtxHeapLayout 2 1) (i k : ℕ) :=
  let q := v.q i
  let rs := [(39,v.acc i k),(55,q%B),(61,(Wide.mu q).1),(64,(Wide.mu q).2)] ++ v.regs L i
  if v.s.width = 4 then point 74
    ([(72,k),(40,v.slot i),(69,v.row i),(65,L.inAddrs 0),(70,v.scalar.toNat)] ++ rs)
  else if v.scalar then point 195 ([(169,k),(168,ptrX v L i k),(159,ptrY L k)] ++ rs)
  else point 286 ([(237,k),(40,v.slot i),(69,v.row i),(65,L.inAddrs 0),(159,L.inAddrs 1)] ++ rs)

def done (v : Input) (L : PtxHeapLayout 2 1) (i k : ℕ) :=
  point 380 ((39,v.acc i k)::v.regs L i)

def head (v : Input) (L : PtxHeapLayout 2 1) (i k : ℕ) :=
  if k < v.s.cols then running v L i k else done v L i k

def rowRaw (s : Shape) (i : ℕ) :=
  low (divWord i s.stride (inverse s.stride)) s.cols

def startRaw (s : Shape) (i : ℕ) :=
  let r := rowRaw s i
  minus (plus i (low s.stride (minus r (DoubleWord.high i (inverse s.stride)))))
    (Mod64.cut i s.stride)

theorem row_eq (h : Valid v) (hi : i < v.size) : rowRaw v.s i = v.row i := by
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have x := h.cell hi h.shape.cols
  rw [Nat.add_zero] at x
  rw [rowRaw,div_eq b h.shape.stride h.shape.small.2.2.2.2.1,low_eq]
  exact Nat.mod_eq_of_lt (x.trans h.shape.small.2.2.2.2.2)

theorem start_eq (h : Valid v) (hi : i < v.size) :
    startRaw v.s i = v.left i 0 := by
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have x := (h.left hi h.shape.cols).trans (h.shape.bound.trans (by decide : 2^62 < B))
  rw [startRaw,row_eq h hi,Mod64.shiftRow b h.shape.stride h.shape.small.2.2.2.2.1]
  simp only [Input.left,Input.slot,Nat.add_zero] at x ⊢
  exact Nat.mod_eq_of_lt x

theorem first (h : Valid v) (d : Device v.call P L code) (hi : i < v.size)
    (r : Accesses P.init M R) :
    Through P t R W M ((v.cycle L).body i) M (head v L i 0) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have slot : modWord i v.s.stride (inverse v.s.stride) = v.slot i :=
    mod_eq b h.shape.stride h.shape.small.2.2.2.2.1
  let j := limbRaw v.s (modWord i v.s.stride (inverse v.s.stride))
  have eq : j = v.s.limb (v.slot i) := by
    rw [show j = limbRaw v.s (modWord i v.s.stride (inverse v.s.stride)) from rfl,slot]
    exact Regs.limb h.shape ((h.slot i).trans h.shape.small.2.2.2.2.1)
  have q := u.field args (h.shape.limb _) eq
  have pair := u.pair args (h.shape.limb _) eq
  have addr (a : ℕ) : offset (plus a 72) 8 = offset a 80 := by
    rw [offset_eq,offset_eq,plus_eq,Nat.mod_add_mod,Nat.add_assoc]
  have upper := move pair.2 (addr _)
  have arg := u.viaTail (j:=0) args rfl (bool_lt v.scalar)
  have nz := congrArg some ((zero64 h.shape.small.2.1).trans
    (decide_eq_false (Nat.ne_of_gt h.shape.cols)))
  have w := isFour h.shape.width_lt
  have sl := congrArg some slot
  have row := congrArg some (row_eq h hi)
  have zero := congrArg some (show 0 = v.acc i 0 by simp [Input.acc])
  rw [head,ite_eq_left h.shape.cols,running]
  rcases h.shape.width with width|width
  · rw [ite_eq_left width]
    have narrow := congrArg some (w.trans (decide_eq_true width))
    refine through (path:=.block 29 [.load (v.q i%B),.load ((Wide.mu (v.q i)).1)] (.branch false
      (.block 9 [.load ((Wide.mu (v.q i)).2),.load (L.inAddrs 0),.load v.scalar.toNat]
      (.branch true (.block 2 [] .stop))))) (d.code t) ?_
    exact path%[21,q,5,pair.1,1,nz,1,upper,u.input 0,4,arg,1,narrow,2,rfl,rfl,rfl,sl,row,rfl,rfl,
      zero,kept% 18]
  · rw [ite_eq_right (show v.s.width ≠ 4 by omega)]
    have narrow := congrArg some (w.trans (decide_eq_false (by omega)))
    cases e : v.scalar
    · rw [ite_eq_right (by decide : ¬false = true)]
      have rhs := congrArg some ((flag v.scalar).trans (decide_eq_true e))
      refine through (path:=.block 29 [.load (v.q i%B),.load ((Wide.mu (v.q i)).1)] (.branch false
        (.block 9 [.load ((Wide.mu (v.q i)).2),.load (L.inAddrs 0),.load v.scalar.toNat]
        (.branch false (.branch true (.block 3 [.load (L.inAddrs 1)] (.branch true (.block 2 []
        .stop)))))))) (d.code t) ?_
      exact path%[21,q,5,pair.1,1,nz,1,upper,u.input 0,4,arg,1,narrow,rfl,1,u.input 1,1,rhs,2,rfl,
        rfl,rfl,sl,row,rfl,rfl,zero,kept% 18]
    · rw [ite_eq_left rfl]
      have rhs := congrArg some ((flag v.scalar).trans (decide_eq_false (by simp [e])))
      have px := congrArg some (show plus (L.inAddrs 0) (scaled (startRaw v.s i) 3) =
          ptrX v L i 0 by rw [start_eq h hi];rfl)
      have py := congrArg some (show L.inAddrs 1 = ptrY L 0 by
        have bound := (d.io t).ok.in_bounds 1
        have limit := bound.2.1
        rw [ptrY,scaled_eq (by decide),Nat.zero_mul,Nat.zero_mod,plus_eq,Nat.add_zero,
          Nat.mod_eq_of_lt (by unfold base;omega)])
      refine through (path:=.block 29 [.load (v.q i%B),.load ((Wide.mu (v.q i)).1)] (.branch false
        (.block 9 [.load ((Wide.mu (v.q i)).2),.load (L.inAddrs 0),.load v.scalar.toNat]
        (.branch false (.branch true (.block 3 [.load (L.inAddrs 1)] (.branch false (.block 11 []
        .stop)))))))) (d.code t) ?_
      exact path%[21,q,5,pair.1,1,nz,1,upper,u.input 0,4,arg,1,narrow,rfl,1,u.input 1,1,rhs,11,rfl,
        rfl,rfl,px,py,zero,kept% 18]

theorem readX {e : Env Reg Loc} (h : Valid v) (hi : i < v.size) (hk : k < v.s.cols)
    (u : Source v.call L e M R) {j : ℕ} (w : v.s.width = 2^j) (sm : j ≤ 3) :
    Load e R M .generic (2^j) (IntOp.ptr (L.inAddrs 0) (xIndex v i k) j) (v.a i k) := by
  rw [xIndex_eq h hi hk]
  exact u.genericAt (v:=v.s.matrix v.x) 0 rfl (h.left hi hk) w sm

theorem readY {e : Env Reg Loc} (h : Valid v) (i : ℕ) (hk : k < v.s.cols)
    (u : Source v.call L e M R) (poly : v.scalar = false) {j : ℕ}
    (w : v.s.width = 2^j) (sm : j ≤ 3) :
    Load e R M (.sp .global) (2^j) (IntOp.ptr (L.inAddrs 1) (yIndex v i k) j) (v.b i k) := by
  rw [yIndex_eq h i hk,Input.b,ite_eq_right (by simp [poly])]
  exact u.readAt (v:=v.rhs) 1 rfl (by simpa [Input.rhs,poly] using h.right i hk)
    (by simpa [Input.rhs,poly] using w) sm

theorem readScalar {e : Env Reg Loc} (i : ℕ) (hk : k < v.s.cols)
    (u : Source v.call L e M R) (scalar : v.scalar = true) :
    Load e R M (.sp .global) 8 (IntOp.ptr (L.inAddrs 1) k 3) (v.b i k) := by
  rw [Input.b,ite_eq_left scalar]
  exact u.readAt (v:=v.rhs) 1 rfl (by simpa [Input.rhs,scalar] using hk)
    (j:=3) (by simp [Input.rhs,scalar]) (by decide)

end SigabaNeo.Lattices.GPU.Runtime.Dot
