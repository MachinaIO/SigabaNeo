import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBallot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterGadget
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveCall
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CandidateRun

/-! # The shared tape cursor of an eight-lane Gaussian draw -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 32768
set_option maxHeartbeats 5500000


/-- A draw starts at the corrected floor. The same 128-bit remainder
is used for the floating filter and for the exact test. -/
structure Draw (p : Plan) where
  state : Stage p
  tape : WordTape
  floor : ℕ
  rem : ℕ

structure Digit where
  value : ℕ
  pos : ℕ

namespace Draw

variable {p : Plan} (a : Draw p) (pos i : ℕ)

def pace := a.state.step
def index := pos+a.pace*i
def word (j : ℕ) := (a.tape (p.localWord a.state.row j)).val
def fits := a.index pos i + a.pace ≤ p.limit
instance : Decidable (a.fits pos i) := by unfold fits;infer_instance
def first := if a.fits pos i then a.word (a.index pos i) else 0
def extra := if a.fits pos i ∧ a.pace = 2 then a.word (a.index pos i+1) else 0
def offer := Candidate.sample a.floor a.state.half (a.first pos i) (a.extra pos i)
def delta := ((a.offer pos i).value+2^64-a.floor)%2^64

def distance :=
  let u := a.delta pos i
  if 0 < Lachesis.toInt 64 u then (a.state.divisor*u+2^192-a.rem)%2^192
  else (a.state.divisor*((2^64-u)%2^64)+a.rem)%2^192

def quick := Screen.positional (a.distance pos i) p.s.logG a.state.left a.state.right
  (a.offer pos i)
def vote := decide (a.quick pos i ≠ some false)
def winner := Lanes.first (Lanes.ballot (a.vote pos) 8) 8
def used := a.index pos (a.winner pos+1)
def test : Resolve.Test :=
  ⟨a.distance pos i,a.state.left,a.state.right,p.s.logG,(a.offer pos i).b,(a.offer pos i).top.val⟩
def suffix (j : ℕ) := a.word (a.used pos+j)
def resolve := (a.test pos i).accept (a.suffix pos 0) (a.suffix pos 1) (a.suffix pos 2)
def accept := (a.quick pos i).getD (a.resolve pos i)
def tied := (a.quick pos (a.winner pos)).isNone
def advance := if a.tied pos then a.used pos+3 else a.used pos
def accepted : Digit := ⟨(a.offer pos (a.winner pos)).value,a.advance pos⟩

/-- Only the first live lane can consume three more words. When no lane
votes the whole group advances, even at the right edge of the tape. -/
def run : ℕ → ℕ → Option Digit
  | 0,_ => none
  | fuel+1,k =>
    if k+a.pace ≤ p.limit then
      if a.winner k = 8 then run fuel (k+8*a.pace)
      else if a.tied k && decide (p.limit < a.used k+3) then none
      else if a.accept k (a.winner k) then some (a.accepted k)
      else run fuel (a.advance k)
    else none

def sample := a.run p.limit pos

structure Valid : Prop where
  state : a.state.Valid
  floor : a.floor < 2^64
  rem : a.rem < 2^128

variable {a pos i}

theorem Valid.pace_eq (h : a.Valid) : a.pace = 1 ∨ a.pace = 2 := h.state.step_eq

theorem first_lt (a : Draw p) (pos i : ℕ) : a.first pos i < 2^64 := by
  unfold first
  split
  · exact Fin.isLt _
  · decide

theorem value_lt (a : Draw p) (pos i : ℕ) : (a.offer pos i).value < 2^64 :=
  (Candidate.sample_bound _ _ _ _).2

theorem bucket_le (a : Draw p) (pos i : ℕ) : (a.offer pos i).b ≤ 16 :=
  (Candidate.sample_bound _ _ _ _).1

theorem distance_lt (a : Draw p) (pos i : ℕ) : a.distance pos i < 2^192 := by
  simp only [distance]
  split <;> exact Nat.mod_lt _ (by decide)

theorem Valid.test (h : a.Valid) (pos i : ℕ) : (a.test pos i).Valid := by
  have := h.state.plan.shape.g_bound
  exact ⟨a.distance_lt _ _,h.state.left_range.2,h.state.right_range.2,
    show p.s.g < 2^64 by omega,(a.bucket_le _ _).trans (by decide),
    (a.offer pos i).top.isLt⟩

theorem winner_le (a : Draw p) (pos : ℕ) : a.winner pos ≤ 8 :=
  (Lanes.first_spec _ _).1

theorem Valid.index_lt (h : a.Valid) (start : pos ≤ p.limit) (hi : i ≤ 8) :
    a.index pos i < 2^37 := by
  have := h.state.plan.budget
  unfold index
  rcases h.pace_eq with e|e <;> rw [e] <;> omega

theorem Valid.used_range (h : a.Valid) (start : pos ≤ p.limit) (win : a.winner pos < 8) :
    pos < a.used pos ∧ a.used pos < 2^37 := by
  refine ⟨?_,h.index_lt start win⟩
  unfold used index
  rcases h.pace_eq with e|e <;> rw [e] <;> omega

theorem Valid.advance_range (h : a.Valid) (start : pos ≤ p.limit) (win : a.winner pos < 8) :
    pos < a.advance pos ∧ a.advance pos < 2^38 := by
  have := h.used_range start win
  unfold advance
  split <;> omega

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
