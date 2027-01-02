import SigabaNeoStd.Lattices.GPU.Trapdoor.Parameters
import Front.Kernel

/-! # Native launch descriptors of the MP12 sampler

The two controllers share matrix multiplication and both transform paths.
A grid's y axis is sliced into launches, with the starting polynomial
carried in the argument list. Memory is attached at the launch boundary. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled

open Lachesis.Front

inductive Shared where
  | forward | inverse | transform | product
  deriving DecidableEq, Repr

inductive KeyOp where
  | common (e : Shared)
  | roots | uniform | subtract | identity | norm
  deriving DecidableEq, Repr

inductive SampleOp where
  | common (e : Shared)
  | white | publicLift | lift | normV | first | init | advance | dot | refill | gadget | finish
  deriving DecidableEq, Repr

structure Launch (κ : Type) where
  op : κ
  grid : ℕ × ℕ × ℕ
  block : ℕ × ℕ × ℕ
  args : List ℕ
  dyn : ℕ := 0
  deriving Repr, DecidableEq

def Launch.native {κ : Type} (j : Launch κ) (heap : List Alloc) : KLaunch :=
  { grid := j.grid, block := j.block, args := j.args, dyn := j.dyn, allocs := heap, arch := 89 }

/-- Addresses are byte addresses. The controller can reuse the same location
for fresh tapes. Proposal storage is immediately followed by the workspace. -/
structure Addresses where
  key : ℕ
  coins : ℕ
  temp : ℕ
  draw : ℕ
  target : ℕ
  out : ℕ
  deriving Repr, DecidableEq

def Addresses.work (a : Addresses) (s : Shape) := a.draw + s.drawBytes

namespace Launch

open Shape

variable {κ : Type}

def grid1 (op : κ) (x : ℕ) (args : List ℕ) (threads := 256) (y := 1) : Launch κ :=
  ⟨op,(x,y,1),(threads,1,1),args,0⟩

def blocks (n : ℕ) := (n+255)/256

/-- Spill large grids into the y and z dimensions, with x fastest. -/
def linearGrid (n width : ℕ) : ℕ × ℕ × ℕ :=
  let blocks := (n+width-1)/width
  let x := min blocks (2^31-1)
  let rows := (blocks+x-1)/x
  let y := min rows 65535
  (x,y,(rows+y-1)/y)

def linear (op : κ) (n : ℕ) (args : List ℕ) (threads := 256) :=
  Launch.mk op (linearGrid n 256) (threads,1,1) args 0

def chunks (polys : ℕ) (f : ℕ → ℕ → Launch κ) : List (Launch κ) :=
  (List.range ((polys+65534)/65535)).map fun i ↦
    f (i*65535) (min 65535 (polys-i*65535))

theorem chunk (polys i : ℕ) (hi : i < polys) :
    i/65535 < (polys+65534)/65535 ∧
    i%65535 < min 65535 (polys-i/65535*65535) ∧
    i/65535*65535+i%65535 = i := by omega

theorem chunk_bounds {polys i : ℕ} (hi : i < (polys+65534)/65535) :
    0 < min 65535 (polys-i*65535) ∧
    i*65535 + min 65535 (polys-i*65535) ≤ polys := by omega

/-- The six 64-bit fields in a RawMatrixLimb. The fifth contains the word
size and the index into the root tables, both 32-bit. -/
def view (n size addr rows cols limb p : ℕ) (step := 1)
    (transpose := false) (conjugate := false) : ℕ :=
  let stride := size*n*step
  let base := if conjugate then addr+(n-1)*size else addr
  let inc := if conjugate then 2^64-size else size
  pack 64 [base, if transpose then stride else cols*stride,
    if transpose then rows*stride else stride, inc, size+2^32*limb, p]

/-- Each view array has capacity 16, with zero-initialized unused slots. -/
def views (vs : List ℕ) := pack 384 vs

structure Limb where
  src : ℕ
  dst : ℕ
  index : ℕ
  p : ℕ
  deriving Repr

variable (s : Shape) (a : Addresses)

def batch (size count step : ℕ) (inverse : Bool) (ls : List Limb) : ℕ :=
  let v := fun (l : Limb) ptr ↦ view s.n size ptr count 1 l.index l.p step
  let roots := ls.map fun l ↦ a.key+s.roots l.index inverse
  let table := fun (k : ℕ) ↦ pack 64 (roots.map (· + 8*k))
  let pointers := pack 1024 [table 0,table s.n,table (2*s.n),table (2*s.n+1)]
  views (ls.map fun l ↦ v l l.src) +
    2^6144 * (views (ls.map fun l ↦ v l l.dst) + 2^6144 * pointers)

variable (common : Shared → κ)

def transform (forward : Bool) (size polys step : ℕ) (ls : List Limb) : List (Launch κ) :=
  let desc := batch s a size polys step (!forward) ls
  chunks polys fun start rows ↦
    let dim := (1,rows,ls.length)
    if size = 4 ∧ 128 ≤ s.n ∧ s.n ≤ 4096 then
      ⟨common (if forward then .forward else .inverse),dim,(s.n/4,1,1),
        [desc,1,s.n,s.n,start,0],8*s.n⟩
    else
      ⟨common .transform,dim,(256,1,1),[desc,s.n,start,(!forward).toNat],0⟩

def publicNtt (forward : Bool) (i : ℕ) (t : Modulus) (ptr polys step : ℕ) :=
  transform s a common forward 8 polys step [⟨ptr,ptr,2+i,t.p⟩]

def scratch (l : ℕ) := if l = 0 then Shape.main else Shape.aux

def ntt (forward : Bool) (polys count : ℕ) (src dst : ℕ → ℕ) (first := 0) :=
  transform s a common forward 4 polys 1 ((List.range count).map fun j ↦
    ⟨src (first+j),dst (first+j),first+j,scratch (first+j)⟩)

def publicDot (i : ℕ) (t : Modulus) (row matrix out rows inner step : ℕ) : Launch κ :=
  let limb := fun addr r c stride ↦ views [view s.n 8 addr r c i t.p stride]
  ⟨common .product, ((s.n+63)/64,rows,1),(64,4,1),
    [limb matrix rows inner 1, limb row inner 1 s.count, limb out rows 1 step,
      0,inner,1,1,rows,s.n,0,0,0,t.mu],0⟩

inductive Op where
  | direct | transpose | conjugate
  deriving DecidableEq

def multiply (count : ℕ) (left right dst : ℕ → ℕ) (rows inner cols : ℕ)
    (op := Op.direct) (transposeRight := false) (add : Option (ℕ → ℕ) := none) :=
  let operand := fun (ptr : ℕ → ℕ) r c tr conj ↦ views <| (List.range count).map fun i ↦
    view s.n 4 (ptr i) r c i (scratch i) 1 tr conj
  let l := operand left rows inner (op == .transpose) (op == .conjugate)
  let r := operand right inner cols transposeRight false
  let d := operand dst rows cols false false
  let b := (add.map fun ptr ↦ operand ptr rows cols false false).getD 0
  let mu := pack 128 [s.lower.mu,s.upper.mu]
  chunks (rows*cols) fun start len ↦
    ⟨common .product, ((s.n+63)/64,len,count),(64,4,1),
      [l,r,d,b,inner,cols,cols,rows,s.n,start,add.isSome.toNat,0,mu],0⟩

def secret (l : ℕ) := a.key+s.secret l
def gram (l : ℕ) := a.key+s.gram l
def left (l : ℕ) := a.work s+s.left l
def right (l : ℕ) := a.work s+s.right l
def publicRow (i : ℕ) := a.key+s.row+8*i*s.n

def root (t : Modulus) (i : ℕ) : Launch KeyOp :=
  grid1 .roots (blocks s.n) [s.packed,a.key,t.packed s.n,i] 256 2

def prepareTower (t : Modulus) (i : ℕ) : List (Launch KeyOp) :=
  let row := publicRow s a i
  let tail := row+8*s.m*s.count*s.n
  [root s a t (2+i), linear .uniform (s.m*s.cells)
    [s.packed,s.tower i t,a.key,a.coins,a.temp]] ++
  publicNtt s a KeyOp.common true i t row s.m s.count ++
  publicNtt s a KeyOp.common true i t a.temp (s.width*s.m) 1 ++
  [publicDot s KeyOp.common i t row a.temp tail s.width s.m s.count,
    grid1 .subtract (blocks s.cells) [s.packed,s.tower i t,tail]]

def prepare (s : Shape) (a : Addresses) : List (Launch KeyOp) :=
  let t := secret s a
  let g := gram s a
  let limbs := 1+s.wideGram.toNat
  let h := if s.wideGram then g else fun _ ↦ g 1
  [root s a s.lower 0, root s a s.upper 1] ++
  s.basis.zipIdx.flatMap (fun (r,i) ↦ prepareTower s a r i) ++
  ntt s a KeyOp.common true (s.width*s.m) 2 t t ++
  multiply s KeyOp.common limbs t t g s.width s.m s.width .conjugate true ++
  [⟨.identity,(blocks s.n,s.width,limbs),(256,1,1),[s.packed,g 0],0⟩] ++
  ntt s a KeyOp.common false (s.width*s.width) limbs g h ++
  [grid1 .norm s.width [s.packed,a.key]] ++
  ntt s a KeyOp.common true (s.width*s.width) limbs g g (!s.wideGram).toNat

def proposeTower (t : Modulus) (i : ℕ) : List (Launch SampleOp) :=
  let u := a.draw+s.ap+8*i*s.n
  let p := left s a 0
  [linear .publicLift s.coords [s.packed,a.draw,p,t.p]] ++
  publicNtt s a SampleOp.common true i t p s.dim 1 ++
  [publicDot s SampleOp.common i t (publicRow s a i) p u 1 s.dim 1] ++
  publicNtt s a SampleOp.common false i t u 1 1

def propose (s : Shape) (a : Addresses) : List (Launch SampleOp) :=
  let lo := left s a
  let hi := right s a
  let bottom := fun j ↦ lo j+4*s.components*s.m*s.n
  [linear .white s.coords [s.packed,a.coins,a.draw] 64] ++
  s.basis.zipIdx.flatMap (fun (t,i) ↦ proposeTower s a t i) ++
  [linear .lift s.coords [s.packed,a.draw,a.work s]] ++
  ntt s a SampleOp.common true (s.dim*s.components) 2 lo lo ++
  multiply s SampleOp.common 2 (secret s a) lo hi s.width s.m s.components
    .conjugate false (some bottom) ++
  ntt s a SampleOp.common false (s.width*s.components) 2 hi hi ++
  [grid1 .normV s.tiles [s.packed,a.draw,a.work s],
   grid1 .first 1 [s.packed,a.key,a.draw,a.work s,a.coins+8*s.whiteWords,0]]

def refineOnce (s : Shape) (a : Addresses) (round : ℕ) : List (Launch SampleOp) :=
  let lo := left s a
  let hi := right s a
  (if round = 1 then [grid1 .init s.tiles [s.packed,a.draw,a.work s]] else []) ++
  ntt s a SampleOp.common true (s.width*planes) 2 lo lo ++
  multiply s SampleOp.common 2 (gram s a) lo hi s.width s.width planes ++
  ntt s a SampleOp.common false (s.width*planes) 2 hi hi ++
  [grid1 .advance s.tiles [s.packed,a.work s],
   grid1 .dot s.tiles [s.packed,a.draw,a.work s] 256 planes,
   grid1 .refill 1 [s.packed,a.key,a.draw,a.work s,a.work s+s.comparison,round]]

def finish (s : Shape) (a : Addresses) : List (Launch SampleOp) :=
  let z := right s a
  let az := left s a
  let gadget := fun (t : Modulus) (i : ℕ) ↦ grid1 SampleOp.gadget ((s.n+7)/8)
    [s.packed,s.tower i t,a.draw,a.target,a.coins,a.work s,a.out] 64
  s.basis.zipIdx.map (fun (t,i) ↦ gadget t i) ++
  ntt s a SampleOp.common true s.width s.corrections z z ++
  multiply s SampleOp.common s.corrections (secret s a) z az s.m s.width 1 .transpose ++
  ntt s a SampleOp.common false s.m s.corrections az az ++
  [linear .finish s.coords [s.packed,a.draw,a.work s,a.out]]

end Launch
end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
