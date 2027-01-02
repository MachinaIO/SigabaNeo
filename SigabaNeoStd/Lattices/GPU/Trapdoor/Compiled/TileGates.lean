import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileFill

/-! # Register invariants at each pass and the final barrier -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


def gap (b : Plan) (κ : Bool) (r : ℕ) := Tile.shift b.n.log2 κ r
def short (b : Plan) := decide (b.m ≤ 32)

/-- A single physical warp also covers the entire CTA. For a larger CTA
a warp barrier is possible only *between* two warp-local passes. -/
def usesWarp (b : Plan) (κ : Bool) (r : ℕ) (prev : Bool) :=
  if r = 0 then short b else short b || (prev && warpLocal b.n.log2 κ r)
def scope (w : Bool) : PtxSym.Block.Scope := if w then .warp else .cta

theorem simple (w : Bool) : scope w = .warp ∨ scope w = .cta := by cases w <;> simp [scope]
theorem whole (b : Plan) : Flexible.Whole b.m (scope (short b)) := by
  unfold short scope
  split
  · exact .inr ⟨rfl,of_decide_eq_true ‹_›⟩
  · exact .inl rfl

namespace F

variable (b : Plan) (d : Job) (t : b.Tiles)

def basic : Bindings :=
  [(8,b.n),
   (19,b.recBase t.1+808),(20,d.p%2^32),
   (29,b.n.log2),(30,b.n/2),(31,b.n/2+b.n),(34,t.2),
   (64,b.m),(68,b.number t.1),(73,0),(75,t.2),(88,1024),
   (89,addr (idx b t.2 0)),(91,addr (idx b t.2 1)),(92,addr (idx b t.2 2)),
   (93,addr (idx b t.2 3))]

def test (r : ℕ) (prev : Bool) :=
  point 300 ((247,b.m)::(248,bit prev)::(249,r)::(250,r)::basic b d t)
def after (r : ℕ) : Bindings :=
  (247,b.m)::(249,gap b false r)::(250,r)::(256,Tile.bits false r)::
    (259,bit (warpLocal b.n.log2 false r))::basic b d t
def loopRegs (r : ℕ) : Bindings := (251,r)::after b d t r
def entered (r : ℕ) := point 320 (loopRegs b d t r)
def done (r : ℕ) := point 523 (after b d t r)
def drain := point 533 (basic b d t)
def finish := point 527 (basic b d t)

end F

namespace I

variable (b : Plan) (d : Job) (t : b.Tiles)

def basic : Bindings :=
  [(8,b.n),(13,b.twBase t.1+1536),(15,b.table t.1),(17,b.table t.1+8*b.n),(20,b.recBase t.1+808),(21,d.p%2^32),(30,b.n.log2),(31,b.n/2),(32,b.n/2+b.n),(35,t.2),
   (65,b.m),(69,b.number t.1),(74,0),(76,t.2),(91,1024),
   (95,idx b t.2 1),(113,idx b t.2 2),
   (127,addr (idx b t.2 2)),(130,idx b t.2 3),(144,addr (idx b t.2 3))]

def loopRegs (r : ℕ) : Bindings := (146,b.m)::(147,gap b true r)::(149,r)::basic b d t
def test (r : ℕ) (prev : Bool) :=
  point 176 ((148,bit prev)::loopRegs b d t r)
def entered (r : ℕ) := point 189 (loopRegs b d t r)
def done (r : ℕ) := point 394 (loopRegs b d t r)
def drain := point 410 (basic b d t)
def finish := point 404 (basic b d t)

end I


def gate (κ : Bool) (b : Plan) (d : Job) (t : b.Tiles) (r : ℕ) (w : Bool) : Thread :=
  if r = 0 then
    if κ then point (if w then 407 else 409) (I.basic b d t)
    else point (if w then 530 else 532) (F.basic b d t)
  else if κ then point (if w then 186 else 188) (I.loopRegs b d t r)
    else point (if w then 317 else 319) (F.loopRegs b d t r)

def boundary (κ : Bool) (b : Plan) (d : Job) (t : b.Tiles) (r : ℕ) (prev : Bool) :=
  gate κ b d t r (usesWarp b κ r prev)

def entered (κ : Bool) (b : Plan) (d : Job) (t : b.Tiles) (r : ℕ) :=
  if κ then I.entered b d t r else F.entered b d t r
def completed (κ : Bool) (b : Plan) (d : Job) (t : b.Tiles) (r : ℕ) :=
  if κ then I.done b d t r else F.done b d t r
def drain (κ : Bool) (b : Plan) (d : Job) (t : b.Tiles) :=
  if κ then I.drain b d t else F.drain b d t

variable {prev w : Bool} {z : Thread}

theorem at_gate (h : Live z (gate κ b d t r w)) :
    reached ((b.fast κ heap).env t) z (scope w) := by
  cases w <;> rw [scope] <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> rw [reached,h.pc]
  all_goals
    by_cases hr : r = 0 <;> rw [gate] <;> simp only [hr,ite_false,ite_true] <;>
      cases κ <;> rfl

theorem short_eq (h : b.Tiled κ) : taken (ltU 32 b.m 33) = short b := by
  rw [lt_branch (by have := h.sizeOf;omega) (by decide),short]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem initTest (h : b.Tiled κ) :
    taken (AluOp.apply (.setp .eq 32 true) [b.n.log2,0]) = false := by
  have := h.low
  have := h.high
  rw [signed_eq (by omega) (by decide),taken_bit,decide_eq_false (by omega)]

theorem firstPass (h : b.Tiled κ) (t : b.Tiles) :
    let P := b.fast κ heap
    Through P t blank blank M (loaded κ b d t) M
      (if κ then I.test b d t b.n.log2 false else F.test b d t b.n.log2 false) := by
  cases κ
  · refine through (C:=ntt_forward_kernel.body)
      (path:=.block 1 [] (.branch false (.block 4 [] .stop))) rfl ?_
    exact path%[1,congrArg some (initTest h),4,rfl,rfl,congrArg some (shr_two h),rfl,rfl,rfl,
      kept% 16]
  · have e : 0 = gap b true b.n.log2 := by simp [gap,Tile.shift]
    refine through (C:=ntt_inverse_kernel.body)
      (path:=.block 1 [] (.branch false (.block 4 [] .stop))) rfl ?_
    exact path%[1,congrArg some (initTest h),4,rfl,rfl,rfl,congrArg some (shr_two h),congrArg some e,
      rfl,kept% 20]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
