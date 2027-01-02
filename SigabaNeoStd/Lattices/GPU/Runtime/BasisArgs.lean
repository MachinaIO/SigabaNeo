import SigabaNeoStd.Lattices.GPU.Runtime.MixedTraverse
import SigabaNeoStd.Lattices.GPU.Runtime.WideQuotient
import SigabaNeoStd.Lattices.GPU.Runtime.WordOps
import SigabaNeoStd.Lattices.GPU.Runtime.DecodeBasis

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4700000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
abbrev code := basis_kernel.body

/-! One job per source group, polynomial and requested coefficient.
The final group may be short. Modes 0 through 3 respectively evaluate
an unsigned representative, a centered representative, the corrected
difference from a retained tower, or a rounded change of scale.
Weighted conversion centers each normalized summand separately. -/

structure Target where
  modulus : ℕ
  scale : ℕ
  index : ℕ
  correction : ℕ

def Target.word (t : Target) (j : ℕ) : ℕ :=
  if j = 0 then t.modulus%B else if j = 1 then t.scale%B else
  if j = 2 then t.index%B else if j = 3 then t.correction%B else
  if j = 4 then (Wide.mu t.modulus).1 else (Wide.mu t.modulus).2

structure Input where
  s : Shape
  x : ℕ → ℕ
  mode : ℕ
  weighted : Bool
  boolean : Bool
  chunk : ℕ
  sources : ℕ
  start : ℕ
  length : ℕ
  limbs : ℕ
  width : ℕ
  src : ℕ → Mixed.Entry
  target : ℕ → Target
  weights : ℕ → ℕ

namespace Input
variable (v : Input)
def groups := (v.sources-1)/v.chunk+1
def work := v.s.polys*v.groups*v.length
def count := v.s.polys*v.groups*v.limbs*v.length
def header := [v.mode,v.limbs,v.width,v.chunk,v.sources,v.start,v.length,v.weighted.toNat,
  v.boolean.toNat,v.groups,inverse v.length,inverse v.s.polys]
def targets := List.ofFn fun i : Fin (v.limbs*6) => (v.target (i.val/6)).word (i.val%6)
def weightTable :=
  if v.weighted then List.ofFn fun i : Fin (v.sources*v.limbs) => v.weights i%B else []
def tail := v.targets ++ v.weightTable
def args := v.header ++ Mixed.table v.src v.sources ++ v.tail
def call : Invocation 1 where
  work := v.work
  params := v.s.params v.args
  inputs := fun _ => v.s.matrix v.x
  count := v.count
  width := v.width
  scratch := if v.weighted then 0 else 8*(v.s.polys*v.sources*v.length)

def row (i : ℕ) := i/v.length
def poly (i : ℕ) := v.row i%v.s.polys
def group (i : ℕ) := v.row i/v.s.polys
def pos (i : ℕ) := i%v.length
def first (i : ℕ) := v.group i*v.chunk
def size (i : ℕ) := min (v.sources-v.first i) v.chunk
def baseAt (i : ℕ) := v.poly i*v.s.stride+(v.pos i+v.start)
def stream (i : ℕ) := Mixed.series v.s v.x v.src (v.first i) (v.baseAt i)
def atSource (i j : ℕ) := v.src (j+v.first i)
def q (i j : ℕ) := (v.stream i).q j
def p (k : ℕ) := (v.target k).modulus
def raw (i j : ℕ) := (v.stream i).raw j
def digit (i j : ℕ) := (v.stream i).digit j
def scaledAt (i j : ℕ) := (v.stream i).normalized j
def negative (i j : ℕ) := (v.stream i).negative j
def centered (i : ℕ) := decide (v.mode ≠ 0) && v.negative i (v.size i)
def seed (i k : ℕ) := if v.centered i then v.p k-1 else 0
def exactValue (i k : ℕ) := (v.stream i).eval (v.p k) (v.size i) (v.seed i k)

def negated (i j : ℕ) := decide (v.q i j < 2*v.scaledAt i j)
def magnitude (i j : ℕ) :=
  if v.negated i j then v.q i j-v.scaledAt i j else v.scaledAt i j
def weight (i k j : ℕ) := v.weights ((j+v.first i)*v.limbs+k)%B
def term (i k j : ℕ) := v.magnitude i j*v.weight i k j%v.p k
def sum (v : Input) (i k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let a := v.sum i k j
    if v.negated i j then (a+v.p k-v.term i k j)%v.p k else (v.term i k j+a)%v.p k

def evaluation (i k : ℕ) := if v.weighted then v.sum i k (v.size i) else v.exactValue i k
def product (i k : ℕ) := (v.target k).scale%B*v.evaluation i k%v.p k
def retained (i k : ℕ) := v.s.atWord v.x ((v.target k).index*v.s.degree+v.baseAt i)
def corrected (i k : ℕ) :=
  let diff := (v.retained i k%v.p k+v.p k-v.product i k)%v.p k
  (v.target k).correction%B*diff %v.p k
def rounded (i k : ℕ) := (v.stream i).rounded (v.p k) (v.size i)
def result (i k : ℕ) :=
  if v.mode = 3 then
    if v.boolean then (decide (v.rounded i k ≠ 0)).toNat else v.rounded i k
  else if v.mode = 2 then v.corrected i k else v.product i k

def owner (u : ℕ) := u/v.length/v.limbs*v.length+u%v.length
def col (u : ℕ) := u/v.length%v.limbs
def value (u : ℕ) := v.result (v.owner u) (v.col u)
def dst (i k : ℕ) := (v.row i*v.limbs+k)*v.length+v.pos i

def buf (i : ℕ) := (v.poly i*v.sources+v.first i)*v.length+v.pos i
def scratch (i j : ℕ) := Storage.slot (v.buf i) v.length j
def temp (i u : ℕ) := ∃ j < v.size i, u = v.scratch i j
def own (i : ℕ) := Storage.own v.call v.owner v.temp i
def access (i : ℕ) := Storage.access (v.own i)
def saved (i j : ℕ) := Storage.saved (v.stream i) (v.buf i) v.length j

def argsPtr (a : ℕ) := plus (plus a (scaled (low v.s.limbs 3) 3)) 72
def targetOrigin := plus (low v.sources 3) 12
def sourceOrigin := plus (low v.s.limbs 3) 21
def weightOrigin := plus (plus v.targetOrigin (low v.s.limbs 3)) 9
def origin (i : ℕ) := plus v.sourceOrigin (low (v.first i) 3)

def regs (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) : Bindings :=
  [(30,i),(34,v.work),(46,v.call.step),(19,v.s.polys),(49,v.s.stride),
    (8,L.paramsAddr),(9,v.s.limbs),(10,v.s.degree),(14,v.argsPtr L.paramsAddr),
    (15,v.mode),(16,v.limbs),(20,v.weighted.toNat),(21,v.sources),(23,v.targetOrigin),
    (33,v.length),(36,v.chunk),(37,v.start),(38,inverse v.length),(39,inverse v.s.polys),
    (40,v.s.width),(41,L.inViewsDescAddr),(42,v.width),(43,v.sourceOrigin),(48,v.weightOrigin),
    (50,L.scratchAddr),(51,L.outViewsDescAddr)]

def cycle (v : Input) (L : PtxHeapLayout 1 1) : Cycle :=
  ⟨49,1654,1653,1325,v.regs L⟩

end Input

variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i : ℕ}

structure Valid (v : Input) : Prop where
  shape : v.s.Valid
  mode : v.mode < 4
  ordinary : v.mode = 3 → v.weighted = false
  length : 0 < v.length
  range : v.start+v.length ≤ v.s.degree
  sources : 0 < v.sources
  srcLimit : v.sources < B
  chunk : 0 < v.chunk
  chunkLimit : v.chunk < B
  index : ∀ j < v.sources, (v.src j).index < v.s.limbs
  limbs : 0 < v.limbs
  width : v.width = 4 ∨ v.width = 8
  target : ∀ k < v.limbs, 2 ≤ v.p k ∧ v.p k ≤ 2^(8*v.width)
  retained : v.mode = 2 → ∀ k < v.limbs, (v.target k).index < v.s.limbs
  bound : v.count < 2^62


end SigabaNeo.Lattices.GPU.Runtime.Basis
