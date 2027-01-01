import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory

/-!
# Launch layout of `gadget_kernel`

The kernel runs in blocks of 64 threads. A thread with global index `g`
serves coefficient `g/8` and is lane `g%8` of it. Coefficient `i` reads the
target word `i`, the status word of the proposal and the word `i` of its
`ap` row. The number of blocks stays a parameter, and threads from 8192 on
leave at the guard.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The pointer arguments and the grid of one launch. -/
structure Params where
  base : ℕ
  width : ℕ
  draw : Buffer
  target : Buffer
  coins : Buffer
  work : Buffer
  out : Buffer
  blocks : ℕ
  heap : List Alloc

variable {p : Params}

def Params.args (p : Params) :=
  [p.draw.addr,p.target.addr,p.coins.addr,p.work.addr,p.out.addr]

def launch (p : Params) := shape 64 p.blocks 1 1 p.args p.heap

abbrev machine (p : Params) := (launch p).prog (kernel p.base p.width)
abbrev Id (p : Params) := Lanes 64 p.blocks 1 1

/-- Global thread index `ctaid.x*ntid.x+tid.x`. -/
def thread (t : Id p) := t.1.val*64+t.2.val

/-- Index of the coefficient that the thread serves. -/
def coeff (t : Id p) := thread t/8
def lane (t : Id p) := thread t%8

/-- Number of coefficients of one polynomial. -/
def degree := 1024

/-- Threads that pass the guard at instruction 11. -/
def Active (t : Id p) := coeff t < degree

instance (t : Id p) : Decidable (Active t) := inferInstanceAs (Decidable (_ < _))

theorem block_lt (t : Id p) : t.1.val < p.blocks :=
  Nat.lt_of_lt_of_eq t.1.isLt ((Nat.mul_one _).trans (Nat.mul_one _))

theorem lane_eq (t : Id p) : lane t = t.2.val%8 := by
  unfold lane thread
  omega

theorem lane_lt (t : Id p) : lane t < 8 := Nat.mod_lt _ (by decide)

theorem thread_lt (t : Id p) : thread t < p.blocks*64 := by
  have hb := block_lt t
  have hl : t.2.val < 64 := t.2.isLt
  unfold thread
  omega

theorem thread_eq (t : Id p) : thread t = coeff t*8+lane t := by
  unfold coeff lane
  omega

theorem active_iff (t : Id p) : Active t ↔ thread t ≤ 8191 := by
  unfold Active coeff degree
  omega

theorem thread_unique {s t : Id p} (h : thread s = thread t) : s = t := by
  have hs : s.2.val < 64 := s.2.isLt
  have ht : t.2.val < 64 := t.2.isLt
  unfold thread at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Two threads with the same coefficient and the same lane coincide. -/
theorem coeff_unique {s t : Id p} (hc : coeff s = coeff t) (hl : lane s = lane t) : s = t :=
  thread_unique (by rw [thread_eq,thread_eq,hc,hl])

theorem code (t : Id p) : ((machine p).env t).code = (kernel p.base p.width).body := rfl

theorem window (t : Id p) : ((machine p).env t).window = 0 :=
  Compiled.window (args := p.args) (heap := p.heap) (kernel p.base p.width) t

/-- The special registers `ntid.x`, `ctaid.x` and `tid.x`. -/
def initial (t : Id p) : SymRegs := [(0,64),(1,u t.1.val),(2,u t.2.val)]

theorem start (hx : p.blocks ≤ 2^32) (t : Id p) :
    Abs ((machine p).env t).start 0 (initial t) := by
  have hb := block_lt t
  have hl : t.2.val < 64 := t.2.isLt
  refine ⟨rfl,rfl,?_⟩
  intro r v h
  match r with
  | 0 =>
    have he : (64 : UInt64) = v := Option.some.inj h
    rw [← he]
    rfl
  | 1 =>
    have he : u t.1.val = v := Option.some.inj h
    rw [← he,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt hb]
    rfl
  | 2 =>
    have he : u t.2.val = v := Option.some.inj h
    rw [← he,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt hl]
    rfl
  | _+3 => cases h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry
