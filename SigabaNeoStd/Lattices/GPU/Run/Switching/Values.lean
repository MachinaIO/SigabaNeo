import SigabaNeoStd.GPU.PTX.Block.Warps
import SigabaNeoStd.GPU.PTX.Block.View
import SigabaNeoStd.Lattices.GPU.Run.Words
import SigabaNeoStd.Lattices.GPU.Run.Table

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! Layout of the two cooperative 8192-coefficient basis conversions.
Extension produces one row per source limb. Dropping a limb
operates on two rows in parallel. -/

inductive Mode where
  | up (extended : ℕ)
  | down (add : Bool)
  deriving DecidableEq

abbrev Values := ℕ → UInt64

namespace Mode

def inputs : Mode → ℕ
  | .up _ => 2
  | .down _ => 3

def rows : Mode → ℕ → ℕ
  | .up _, l => l
  | .down _, _ => 2

def cols : Mode → ℕ → ℕ
  | .up e, _ => e
  | .down _, l => l

def tables : Mode → ℕ → ℕ
  | .up e, _ => e
  | .down _, l => l+1

def second : Mode → ℕ
  | .up e => e
  | .down add => add.toNat

def srcRows : Mode → ℕ → ℕ
  | .up _, l => 3*l
  | .down _, l => 2*(l+1)

def src (m : Mode) : Fin m.inputs := ⟨0,by cases m <;> simp [inputs]⟩
def tab (m : Mode) : Fin m.inputs := ⟨1,by cases m <;> simp [inputs]⟩

end Mode

abbrev Layout (m : Mode) := PtxHeapLayout m.inputs 1

/-- Public launch dimensions, independent of all table words. -/
structure Dimensions (m : Mode) where
  l : ℕ
  pos : 0 < l
  enough : l ≤ m.cols l
  limit : 4*m.rows l*m.cols l < 2^31

structure Param (m : Mode) extends Dimensions m where
  table : Values
  nonzero : ∀ j < m.cols l, 0 < (table (49168*j)).toNat

structure Data where
  src : Values
  quad : Values

variable {m : Mode}

namespace Dimensions

variable (p : Dimensions m)
def rows := m.rows p.l
def cols := m.cols p.l
def count := 4*p.rows*p.cols
def gridX := UInt32.ofNat p.count
def grid := p.gridX.toNat * 1 * 1
def config := launch p.gridX 256 16896 true
def params := [u p.l,u m.second]
def srcLen := 8192*m.srcRows p.l
def tabLen := 49168*m.tables p.l
def scratchLen := 8192*p.rows
def outLen := 8192*(p.rows*p.cols)
def sizes : Fin 1 → ℕ := fun _ => 8*p.outLen
def scratch := 8*p.scratchLen

theorem rows_pos : 0 < p.rows := by
  cases m
  · exact p.pos
  · exact Nat.zero_lt_succ _

theorem cols_pos : 0 < p.cols := p.pos.trans_le p.enough

theorem count_pos : 0 < p.count :=
  Nat.mul_pos (Nat.mul_pos (by decide) p.rows_pos) p.cols_pos

theorem grid_eq : p.grid = p.count := by
  have lim : p.count < 2^31 := p.limit
  rw [grid,gridX,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega),Nat.mul_one,Nat.mul_one]

theorem small : p.grid < 2^31 := p.grid_eq.symm ▸ p.limit

theorem grid_pos : 0 < p.grid := p.grid_eq.symm ▸ p.count_pos

instance : NeZero p.grid := ⟨p.grid_pos.ne'⟩

theorem bound : 4*p.rows ≤ p.grid ∧ 4*p.cols ≤ p.grid := by
  rw [grid_eq,count]
  exact ⟨Nat.le_mul_of_pos_right _ p.cols_pos, by
    rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ p.rows_pos)⟩

theorem l_small : p.l < 2^31 := by
  have h : p.l ≤ p.cols := p.enough
  have := p.bound
  have := p.small
  omega

theorem out_eq : p.outLen = p.grid * 2048 := by
  rw [grid_eq,count,outLen];ring

end Dimensions

namespace Param

variable (p : Param m)

def limb (j i : ℕ) := p.table (49168*j+i)
def q (j : ℕ) := p.limb j 0

theorem q_pos {j : ℕ} (hj : j < p.cols) : 0 < (p.q j).toNat := p.nonzero j hj

end Param

abbrev GridId (p : Param m) := Threads p.grid

def Data.views (x : Data) (p : Param m) (i : Fin m.inputs) :=
  if i.val = 0 then ofWords p.srcLen x.src
  else if i.val = 1 then ofWords p.tabLen p.table
  else ofWords (8192*(3*p.l)) x.quad

def initialRegs (p : Param m) (t : GridId p) : SymRegs :=
  [(0,u t.1),(1,u t.2),(2,u p.grid)]

end SigabaNeo.Lattices.GPU.Switching
