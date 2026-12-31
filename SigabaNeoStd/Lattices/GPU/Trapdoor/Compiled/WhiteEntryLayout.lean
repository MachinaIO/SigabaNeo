import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory

/-!
# Launch layout of `white_kernel`

The kernel runs in blocks of 64 threads. A thread with global index `g`
belongs to warp `g/32` and is lane `g%32` of it. A warp owns `row sh` tape
words, where `sh` is the shift of the radix. Lane `l` of warp `k` reads
word `k*row sh+r*pace sh+l` in round `r`, and for a shift above zero also
the word 32 places later. The number of blocks stays a parameter, and
warps from `(136+w)*8` on leave at the guard.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The radix, the gadget width, the pointer arguments and the grid of one
launch. -/
structure Params where
  base : ℕ
  width : ℕ
  coins : Buffer
  draw : Buffer
  blocks : ℕ
  heap : List Alloc

variable {p : Params}

def Params.args (p : Params) := [p.coins.addr,p.draw.addr]

/-- The shift of the radix: a bucket has `2^(21+shift)` points. -/
def Params.shift (p : Params) : ℕ := Decision.shift p.base

/-- Number of warps that draw, each one row of 128 coordinates. -/
def Params.warps (p : Params) : ℕ := (136+p.width)*8

theorem Params.shift_le (p : Params) : p.shift ≤ 30 := Decision.shift_le p.base

def launch (p : Params) := shape 64 p.blocks 1 1 p.args p.heap

abbrev machine (p : Params) := (launch p).prog (kernel p.base p.width)
abbrev Id (p : Params) := Lanes 64 p.blocks 1 1

/-- Global thread index `ctaid.x*ntid.x+tid.x`. -/
def thread (t : Id p) := t.1.val*64+t.2.val
def warp (t : Id p) := thread t/32
def lane (t : Id p) := thread t%32

/-- Index of the first tape word of a lane in a round. -/
def word (t : Id p) (round : ℕ) := warp t*row p.shift+round*pace p.shift+lane t

/-- Index of the second tape word, which a shift above zero reads. -/
def second (t : Id p) (round : ℕ) := word t round+32

/-- Warps that pass the guard at instruction 12. -/
def Active (t : Id p) := warp t < p.warps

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

theorem pace_cases (sh : ℕ) :
    (pace sh = 32 ∧ reserve sh = 768 ∧ row sh = 840) ∨
    (pace sh = 64 ∧ reserve sh = 1536 ∧ row sh = 1608) := by
  unfold row reserve pace
  split
  · exact .inl ⟨rfl,rfl,rfl⟩
  · exact .inr ⟨rfl,rfl,rfl⟩

theorem word_unique {s t : Id p} {i j : ℕ} (hi : i*pace p.shift+lane s < reserve p.shift)
    (hj : j*pace p.shift+lane t < reserve p.shift) (h : word s i = word t j) :
    s = t ∧ i = j := by
  have ls := lane_lt s
  have lt := lane_lt t
  unfold word at h
  rcases pace_cases p.shift with ⟨e₁,e₂,e₃⟩ | ⟨e₁,e₂,e₃⟩ <;> rw [e₁,e₃] at h <;>
    rw [e₁,e₂] at hi hj
  all_goals
    have hw : warp s = warp t := by omega
    have hl : lane s = lane t := by omega
    exact ⟨thread_unique (by rw [thread_eq,thread_eq,hw,hl]),by omega⟩

theorem code (t : Id p) : ((machine p).env t).code = (kernel p.base p.width).body := rfl

/-- Every shift except 11 has the instructions of `listing`. -/
theorem listed (plain : p.shift ≠ 11) (t : Id p) :
    ((machine p).env t).code = listing p.shift p.width :=
  (code t).trans (body_eq p.width plain)

theorem window (t : Id p) : ((machine p).env t).window = 0 :=
  Compiled.window (args := p.args) (heap := p.heap) (kernel p.base p.width) t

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
