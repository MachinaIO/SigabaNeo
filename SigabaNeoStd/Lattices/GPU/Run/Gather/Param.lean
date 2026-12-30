import SigabaNeoStd.Lattices.GPU.Run.Raw.IO
import SigabaNeoStd.Lattices.GPU.Run.Pointwise

/-!
# Dynamic extraction and prefix slicing

The native mxx column gather receives a device index. A scalar
coefficient is one column of degree one. A contiguous prefix uses
one column of the requested length. The descriptor always begins at
the original array address. No operand is indexed on the host.
-/
namespace SigabaNeo.Lattices.GPU.Gather
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Raw

abbrev Layout := Native.Layout

structure Param where
  width : ℕ
  size : ℕ
  count : ℕ
  degree : ℕ
  hw : width = 4 ∨ width = 8
  hc : 0 < count
  hd : 0 < degree
  limit : count < 2^32
  gxMax : degree ≤ (2^31-1)*256
  capacity : count*degree ≤ size

structure Data where
  index : UInt64
  src : ℕ → UInt64

namespace Param
variable (p : Param)

theorem positive : 0 < p.size := (Nat.mul_pos p.hc p.hd).trans_le p.capacity

def Fits : Prop := p.width*p.size + p.width*p.degree + 68*1024*1024 + 80 < 2^47

def gx := Grid.blocksFor p.degree

theorem dim : Native.Shape p.gx 1 1 256 := by
  have := p.hd
  have := p.gxMax
  constructor <;> first | decide | (rw [gx, Grid.blocks_exact p.gxMax];omega)

def get (f : Data) (i : ℕ) :=
  if f.index.toNat < p.count then f.src (f.index.toNat*p.degree+i) else 0

def inputs (f : Data) : Native.Inputs :=
  ![ofWords 1 (fun _ => f.index),array p.width p.size f.src]

def sizes : Native.Sizes := fun _ => p.width*p.degree
def output (f : Data) := array p.width p.degree (p.get f)
def call (f : Data) := Native.call p.gx 1 1 256 (p.inputs f) p.sizes

def descriptor (base cols : ℕ) (i : ℕ) : UInt64 :=
  if i < 6 then field p.width base cols p.degree 0 (u (2^(8*p.width)-1)) i else 0

def src (L : Layout) := p.descriptor (L.inAddrs 1) p.count
def dst (L : Layout) := p.descriptor (L.outAddrs 0) 1

/-- No write occurs for an out-of-bounds column. The dynamic profile
clears the output. A fixed slice needs no memset. -/
def bind (clear : Bool) : Binding 2 1 :=
  ⟨fun L => [Native.words 96 (p.src L), Native.words 96 (p.dst L), L.inAddrs 0,
    0,1,p.count,p.count,1,1,p.degree],clear⟩

def Valid (clear : Bool) (f : Data) := f.index.toNat < p.count ∨ clear = true

end Param

abbrev Id (p : Param) := Pointwise.Id p.degree

variable {p : Param} {t v : Id p} {f : Data}
abbrev k (t : Id p) := Pointwise.index (n := p.degree) t
def Active (t : Id p) (f : Data) := f.index.toNat < p.count ∧ k t < p.degree
def chunk (t : Id p) := bytes 6 (p.width*k t) p.width
def writes (t : Id p) (f : Data) (l : Loc) := Active t f ∧ chunk t l

theorem unique {l : Loc} (h : writes t f l) (g : writes v f l) : t = v := by
  have eq := bytes.unique h.2 g.2
  unfold k Pointwise.index at eq
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem free (t : Id p) (f : Data) (l : Loc) (h : writes t f l) : ¬Block.ro 1 l := by
  rcases h with ⟨_,_,_,rfl⟩
  simp [Block.ro,isWritableAllocIdx]

theorem uncovered {j : ℕ} {clear : Bool} (hj : j < p.sizes 0) (ok : p.Valid clear f)
    (hw : ¬∃ t : Id p, writes t f (.heap 6 j)) :
    (p.bind clear).clear = true ∧ ((p.output f).data.getD j 0).toNat = 0 := by
  have hi : j/p.width < p.degree := Nat.div_lt_of_lt_mul hj
  have pos : 0 < p.width := by have := p.hw;omega
  let t : Id p := (⟨j/p.width/256,by rw [Grid.blocks_exact p.gxMax];omega⟩,
    ⟨j/p.width%256,by omega⟩)
  have eq : k t = j/p.width := pair_eq _ _
  have miss : ¬ f.index.toNat < p.count := by
    intro hit
    apply hw
    refine ⟨t,⟨hit,eq.symm ▸ hi⟩,j%p.width,Nat.mod_lt _ pos,?_⟩
    rw [eq,Nat.div_add_mod]
  have read := byte (f := p.get f) p.hw hi (Nat.mod_lt j pos)
  rw [Nat.div_add_mod,Param.get,ite_eq_right miss] at read
  exact ⟨ok.resolve_left miss,read.trans (by
    rcases p.hw with h|h <;> simp [truncate,h,bits,low32_toNat])⟩

end SigabaNeo.Lattices.GPU.Gather
