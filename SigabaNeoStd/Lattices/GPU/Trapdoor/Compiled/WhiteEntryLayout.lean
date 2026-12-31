import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory

/-!
# Launch layout of `white_kernel`

The kernel runs in blocks of 64 threads. A thread with global index `g`
belongs to warp `g/32` and is lane `g%32` of it. A warp owns 840 tape words,
so lane `l` of warp `w` reads word `w*840+r*32+l` in round `r`. The number
of blocks stays a parameter, and warps from 1336 on leave at the guard.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The pointer arguments and the grid of one launch. -/
structure Params where
  coins : Buffer
  draw : Buffer
  blocks : ℕ
  heap : List Alloc

variable {p : Params}

def Params.args (p : Params) := [p.coins.addr,p.draw.addr]

def launch (p : Params) := shape 64 p.blocks 1 1 p.args p.heap

abbrev machine (p : Params) := (launch p).prog white_kernel
abbrev Id (p : Params) := Lanes 64 p.blocks 1 1

/-- Global thread index `ctaid.x*ntid.x+tid.x`. -/
def thread (t : Id p) := t.1.val*64+t.2.val
def warp (t : Id p) := thread t/32
def lane (t : Id p) := thread t%32

/-- Index of the tape word of a lane in a round. -/
def word (t : Id p) (round : ℕ) := warp t*840+round*32+lane t

/-- Warps that pass the guard at instruction 12. -/
def Active (t : Id p) := warp t < 1336

instance (t : Id p) : Decidable (Active t) := inferInstanceAs (Decidable (_ < _))

theorem block_lt (t : Id p) : t.1.val < p.blocks :=
  Nat.lt_of_lt_of_eq t.1.isLt ((Nat.mul_one _).trans (Nat.mul_one _))

theorem lane_eq (t : Id p) : lane t = t.2.val%32 := by
  unfold lane thread
  omega

theorem lane_lt (t : Id p) : lane t < 32 := Nat.mod_lt _ (by decide)

theorem thread_lt (t : Id p) : thread t < p.blocks*64 := by
  have hb := block_lt t
  have hl : t.2.val < 64 := t.2.isLt
  unfold thread
  omega

theorem thread_eq (t : Id p) : thread t = warp t*32+lane t := by
  unfold warp lane
  omega

theorem thread_unique {s t : Id p} (h : thread s = thread t) : s = t := by
  have hs : s.2.val < 64 := s.2.isLt
  have ht : t.2.val < 64 := t.2.isLt
  unfold thread at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem word_unique {s t : Id p} {i j : ℕ} (hi : i*32+lane s < 840) (hj : j*32+lane t < 840)
    (h : word s i = word t j) : s = t ∧ i = j := by
  have ls := lane_lt s
  have lt := lane_lt t
  unfold word at h
  have hw : warp s = warp t := by omega
  have hl : lane s = lane t := by omega
  exact ⟨thread_unique (by rw [thread_eq,thread_eq,hw,hl]),by omega⟩

theorem code (t : Id p) : ((machine p).env t).code = white_kernel.body := rfl

theorem window (t : Id p) : ((machine p).env t).window = 0 :=
  Compiled.window (args := p.args) (heap := p.heap) white_kernel t

/-- The special registers `tid.x`, `ntid.x` and `ctaid.x`. -/
def initial (t : Id p) : SymRegs := [(0,u t.2.val),(1,64),(2,u t.1.val)]

theorem start (hx : p.blocks ≤ 2^32) (t : Id p) :
    Abs ((machine p).env t).start 0 (initial t) := by
  have hb := block_lt t
  have hl : t.2.val < 64 := t.2.isLt
  refine ⟨rfl,rfl,?_⟩
  intro r v h
  match r with
  | 0 =>
    have he : u t.2.val = v := Option.some.inj h
    rw [← he,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt hl]
    rfl
  | 1 =>
    have he : (64 : UInt64) = v := Option.some.inj h
    rw [← he]
    rfl
  | 2 =>
    have he : u t.1.val = v := Option.some.inj h
    rw [← he,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt hb]
    rfl
  | _+3 => cases h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
