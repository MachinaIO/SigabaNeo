import SigabaNeoStd.Lattices.GPU.Trapdoor.Lengths
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Launch
import SigabaNeoStd.GPU.PTX.Block.Integer
import SigabaNeoStd.Lattices.GPU.Trapdoor.Uniform

/-! # One positional stage and its rational Gaussian arguments -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 32768
set_option maxHeartbeats 5200000


structure Plan where
  s : Shape
  addr : Addresses
  idx : ℕ
  md : Modulus

namespace Plan

variable (p : Plan)

def prime := p.md.p
def digits := p.s.digits
def length := p.s.length p.md
def extras := p.digits-p.length
def limit := p.s.gadgetWords
def radius := 64*p.s.g
def first := p.idx*p.digits
def slot (k : ℕ) := p.idx*p.s.n+k
def start (k : ℕ) := p.idx*p.limit*p.s.n+k
def localWord (k j : ℕ) := j*p.s.n+p.start k
def cell (k j : ℕ) := (p.first+j)*p.s.n+k
def index (k j : ℕ) := (p.s.m+(p.first+j))*p.s.n+k
def dest (k : ℕ) := p.addr.out+8*p.index k 0

structure Valid : Prop where
  shape : p.s.Valid
  index : p.idx < p.s.count
  member : p.md ∈ p.s.basis

variable {p : Plan}

theorem Valid.modulus (h : p.Valid) : p.md.Valid p.s.n :=
  (h.shape.valid _ h.member).1

theorem Valid.prime (h : p.Valid) : 3 ≤ p.prime ∧ p.prime < 2^64 :=
  ⟨h.modulus.1,h.modulus.2.1⟩

theorem Valid.count (h : p.Valid) : 0 < p.length ∧ p.length ≤ p.digits :=
  h.shape.tower_range h.member

theorem Valid.digits (h : p.Valid) : 0 < p.digits ∧ p.digits ≤ 64 := h.shape.digits

theorem Valid.budget (h : p.Valid) : p.limit < 2^36 := h.shape.gadget_words_lt

theorem Valid.radius_lt (h : p.Valid) : p.radius < 2^42 := by
  have := h.shape.g_bound
  unfold radius
  omega

end Plan

/-- The value and height are the residual coefficient and the signed
128-bit lift. The scale is needed only while consuming extra digits. -/
structure Stage (p : Plan) where
  row : ℕ
  i : ℕ
  v : ℕ
  height : ℕ
  scale : ℕ

namespace Stage

variable {p : Plan} (a : Stage p)

def depth := min (p.length-1) (p.digits-a.i)
def weight := p.s.base^a.depth
def prev := squaredLength p.s.base a.depth
def norm := squaredLength p.s.base (a.depth+1)
def numerator :=
  if a.i < p.extras then 0 else if a.i = p.extras then (2^128-a.v)%2^128 else a.height
def divisor :=
  if a.i < p.extras then 1 else if a.i = p.extras then p.prime else a.norm
def factor := if p.extras < a.i then a.weight else 1
def left := if a.i < p.extras then 1 else a.norm
def right := if p.extras < a.i then a.prev else 1
def half := if a.i < p.extras then p.s.g/2 else
  if a.i = p.extras then p.s.liftHalf p.md else p.s.digitHalf
def step := stepWords a.half

structure Valid : Prop where
  plan : p.Valid
  row : a.row < p.s.n
  stage : a.i < p.digits
  v : a.v < 2^64
  height : a.height < 2^128
  scale : a.scale < 2^64

variable {a}

theorem Valid.depth_lt (h : a.Valid) : a.depth < p.length := by
  have := h.plan.count
  unfold depth
  omega

theorem Valid.weight_lt (h : a.Valid) : a.weight < 2^64 :=
  h.plan.shape.weight_lt h.plan.member h.depth_lt

theorem Valid.norm_range (h : a.Valid) : 0 < a.norm ∧ a.norm < 2^128 :=
  ⟨squaredLength_pos _ (Nat.succ_pos _),h.plan.shape.length_bounded h.plan.member h.depth_lt⟩

theorem Valid.prev_lt (h : a.Valid) : a.prev < 2^128 :=
  h.plan.shape.length_bounded h.plan.member h.depth_lt.le

theorem Valid.prev_pos (h : a.Valid) (lt : p.extras < a.i) : 0 < a.prev := by
  have := h.plan.count
  have := h.stage
  unfold Plan.extras at lt
  apply squaredLength_pos
  unfold depth
  omega

theorem Valid.step_eq (_h : a.Valid) : a.step = 1 ∨ a.step = 2 := by
  unfold step stepWords
  split <;> simp

theorem Valid.factor_lt (h : a.Valid) : a.factor < 2^64 := by
  unfold factor;split;exact h.weight_lt;decide

theorem Valid.divisor_range (h : a.Valid) : 0 < a.divisor ∧ a.divisor < 2^128 := by
  have := h.plan.prime
  have := h.norm_range
  unfold divisor
  split_ifs <;> omega

theorem Valid.numerator_lt (h : a.Valid) : a.numerator < 2^128 := by
  have := h.height
  unfold numerator;split_ifs <;> omega

theorem Valid.left_range (h : a.Valid) : 0 < a.left ∧ a.left < 2^128 := by
  unfold left;split;decide;exact h.norm_range

theorem Valid.right_range (h : a.Valid) : 0 < a.right ∧ a.right < 2^128 := by
  unfold right
  split
  next lt => exact ⟨h.prev_pos lt,h.prev_lt⟩
  · decide

theorem Valid.half_lt (h : a.Valid) : a.half < 2^64 := by
  have := h.plan.shape.half_bound p.md
  have := h.plan.shape.g_bound
  unfold half digitHalf
  split_ifs <;> omega

theorem norm_step (a : Stage p) : a.norm = a.prev+a.weight*a.weight :=
  squaredLength_step _ _

end Stage

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
