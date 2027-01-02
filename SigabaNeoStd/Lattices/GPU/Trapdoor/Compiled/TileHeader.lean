import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileArgs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileOps
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileDim

/-! # Reading the tile header and selecting the transform size -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


theorem paramRead (l : Loc) (p : Word.Param l) : d.read b l := .inl (.inl p)
theorem tableRead (l : Loc) (a : d.tables b l) : d.read b l := .inl (.inr a)

def lineBase (t : b.Tiles) (k : ℕ) :=
  (262144+IntOp.wide (t.1.val/(1*b.rows)) k)%2^64

theorem headFacts (h : b.Tiled κ) (t : b.Tiles) :
    (∀ (k : ℕ), k ≤ 1920 → ofInt 64 ((lineBase t 8:ℤ) + ↑k) = b.twBase t.1+k) ∧
    ofInt 64 ((lineBase t 48:ℤ)+808) = b.recBase t.1+768+40 ∧
    (lineBase t 8 + 1536)%2^64 = b.twBase t.1+1536 ∧
    (lineBase t 48 + 808)%2^64 = b.recBase t.1+808 ∧
    (extend (t.1.val/1%b.rows)+b.offset)%2^64 = b.number t.1 ∧
    (t.1.val%1*b.n)%2^32 = 0 ∧
    logWord b.n = b.n.log2 ∧
    AluOp.apply (.shr 32 false) [b.n,1] = b.n/2 ∧
    (AluOp.apply (.shr 32 false) [b.n,1]+b.n)%2^32 = b.n/2+b.n ∧
    AluOp.apply (.sub 32) [(logWord b.n+1)%2^32,logWord b.n] = 1 ∧
    taken (ltU 32 (t.2.val%(b.n/4)) (AluOp.apply (.shr 32 false) [b.n,1])) = true := by
  have y := h.y_lt t.1
  have z := h.z16 t.1
  have lim := h.shape.2.1
  have hi := h.hi
  have e := h.exact
  have lg := h.high
  have recLim : b.recBase t.1 < 263000 := by unfold Plan.recBase; omega
  have twLim : b.twBase t.1 < 263000 := by unfold Plan.twBase; omega
  have p : lineBase t 8 = b.twBase t.1 := by
    rw [lineBase,Nat.one_mul,show t.1.val/b.rows = b.z t.1 from rfl,
      wide_eq (by omega) (by decide),Nat.mul_comm (b.z t.1)]
    exact Nat.mod_eq_of_lt (by omega)
  have q : lineBase t 48 = b.recBase t.1 := by
    rw [lineBase,Nat.one_mul,show t.1.val/b.rows = b.z t.1 from rfl,
      wide_eq (by omega) (by decide),Nat.mul_comm (b.z t.1)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [p,q]
  refine ⟨fun k hk => paramShift (by omega) (by omega),paramShift (by omega) (by omega),
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),?_,by rw [Nat.mod_one,Nat.zero_mul,Nat.zero_mod],log_eq h,
    shr_one h,?_,?_,?_⟩
  · rw [Nat.div_one,extend_eq (show t.1.val%b.rows < 2^32 by unfold Plan.y at y; omega)]
    exact Nat.mod_eq_of_lt ((h.number_lt _).trans h.polys)
  · rw [shr_one h,Nat.mod_eq_of_lt (by omega)]
  · rw [log_eq h,Nat.mod_eq_of_lt (by omega),sub_eq (by omega) (by omega)];omega
  · rw [tid,shr_one h,lt_branch (by omega) (by omega),decide_eq_true (by omega)]

namespace F

def initialRegs (b : Plan) (d : Job) (t : b.Tiles) : Bindings :=
  [(4,b.m),(6,1),(7,b.n),(8,b.n),(14,b.table t.1),(16,b.table t.1+8*b.n),(19,b.recBase t.1+808),(20,d.p%2^32),(23,b.number t.1),(25,0),(29,b.n.log2),(30,b.n/2),(31,b.n/2+b.n),(34,t.2)]

def header (b : Plan) (d : Job) (t : b.Tiles) :=
  point 33 ((33,1)::initialRegs b d t)

theorem start (u : Ready false b d heap t.1) :
    let P := b.fast false heap
    Through P t (d.read b) blank P.init (P.env t).start P.init (header b d t) := by
  have a := u.first (t:=t)
  obtain ⟨atTw,atRec,_,ptr,num,first,lg,half,extra,one,test⟩ := headFacts u.h t
  refine through (C:=ntt_forward_kernel.body)
    (path:=.block 31 [.load 1,.load b.n,.load b.n,.load b.offset,.load (b.table t.1),.load (b.table t.1+8*b.n),.load (d.p%2^32)] (.branch true .stop)) rfl ?_
  exact path%[1,byParam a.columns paramRead rfl,byParam a.n paramRead rfl,byParam a.tile paramRead rfl,
    byParam a.offset paramRead rfl,3,byParam a.root paramRead (atTw 1536 (by decide)),1,
    byParam a.shoup paramRead (atTw 1664 (by decide)),4,byParam a.dst.short paramRead atRec,15,
    congrArg some test,rfl,rfl,congrArg some one,congrArg some (threads b),rfl,rfl,rfl,rfl,rfl,congrArg some ptr,rfl,
    congrArg some num,congrArg some first,congrArg some lg,congrArg some half,congrArg some extra,
    congrArg some (tid t),True.intro]

end F

namespace I

def initialRegs (b : Plan) (d : Job) (t : b.Tiles) : Bindings :=
  [(4,b.m),(6,1),(7,b.n),(8,b.n),(13,b.twBase t.1+1536),(15,b.table t.1),(17,b.table t.1+8*b.n),(20,b.recBase t.1+808),(21,d.p%2^32),(24,b.number t.1),(26,0),(30,b.n.log2),(31,b.n/2),(32,b.n/2+b.n),(35,t.2)]

def header (b : Plan) (d : Job) (t : b.Tiles) :=
  point 34 ((34,1)::initialRegs b d t)

theorem start (u : Ready true b d heap t.1) :
    let P := b.fast true heap
    Through P t (d.read b) blank P.init (P.env t).start P.init (header b d t) := by
  have a := u.first (t:=t)
  obtain ⟨atTw,atRec,p1536,ptr,num,first,lg,half,extra,one,test⟩ := headFacts u.h t
  refine through (C:=ntt_inverse_kernel.body)
    (path:=.block 32 [.load 1,.load b.n,.load b.n,.load b.offset,.load (b.table t.1),.load (b.table t.1+8*b.n),.load (d.p%2^32)] (.branch true .stop)) rfl ?_
  exact path%[1,byParam a.columns paramRead rfl,byParam a.n paramRead rfl,byParam a.tile paramRead rfl,
    byParam a.offset paramRead rfl,4,byParam a.root paramRead (atTw 1536 (by decide)),1,
    byParam a.shoup paramRead (atTw 1664 (by decide)),4,byParam a.dst.short paramRead atRec,15,
    congrArg some test,rfl,rfl,congrArg some one,congrArg some (threads b),rfl,rfl,rfl,congrArg some p1536,rfl,rfl,
    congrArg some ptr,rfl,congrArg some num,congrArg some first,congrArg some lg,congrArg some half,
    congrArg some extra,congrArg some (tid t),True.intro]

end I

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
