import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterWhite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveCoin
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.VoteRanks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Uniform

/-! # White noise from a bounded tape of proposals and comparison words -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


structure Plan where
  s : Shape
  coins : ℕ
  draw : ℕ

namespace Plan

variable (p : Plan)

def exponent := p.s.logG+p.s.gap/2
def need (k : ℕ) := min (p.s.coords-k*128) 128
def reserve := p.s.proposalWords*32*p.s.sampling.whiteRounds
def start (k : ℕ) := p.s.warpWords*k

theorem sigma_eq : p.s.sigma = 2^p.exponent := by
  rw [exponent,pow_add]; rfl

theorem width (hs : p.s.Valid) : p.exponent ≤ 59 := by
  have e := hs.gap_le.2
  unfold scale at e
  unfold exponent
  omega

theorem sigma_lt (hs : p.s.Valid) : p.s.sigma < 2^64 := by
  rw [p.sigma_eq]
  exact Nat.pow_lt_pow_right (by decide) ((p.width hs).trans_lt (by decide))

theorem pace : p.s.proposalWords = 1 ∨ p.s.proposalWords = 2 := by
  unfold proposalWords stepWords
  split <;> simp

theorem rounds (hs : p.s.Valid) : p.s.sampling.whiteRounds < 2^32 :=
  hs.sampling.vals _ (by simp [Sampling.fields])

theorem ties (hs : p.s.Valid) : p.s.sampling.whiteTies < 2^32 :=
  hs.sampling.vals _ (by simp [Sampling.fields])

theorem rowSize : p.s.warpWords = p.reserve+3*p.s.sampling.whiteTies := rfl

theorem reserve_lt (hs : p.s.Valid) : p.reserve < 2^38 := by
  have h := p.rounds hs
  unfold reserve
  rcases p.pace with a|a <;> rw [a] <;> omega

theorem stride_lt (hs : p.s.Valid) : p.s.warpWords < 2^39 := by
  have := p.ties hs
  have := p.reserve_lt hs
  rw [p.rowSize]
  omega

end Plan

/-- The cursor is shared by a whole warp. The first ballot allocates suffix
words. The second allocates output slots, independently of the first. -/
structure Round (p : Plan) where
  tape : WordTape
  row : ℕ
  index : ℕ
  used : ℕ
  made : ℕ

namespace Round

variable {p : Plan} (a : Round p)

def pos (i : ℕ) := p.start a.row+i+p.s.proposalWords*32*a.index
def word (i : ℕ) := (a.tape (a.pos i)).val
def extra (i : ℕ) := if p.s.proposalWords = 2 then (a.tape (a.pos i+32)).val else 0
def offer (i : ℕ) := Candidate.sample 0 (p.s.sigma/2) (a.word i) (a.extra i)
def distance (i : ℕ) := Signed.magnitude (a.offer i).value

def quick (i : ℕ) := Screen.preview p.exponent (a.offer i)

def ties (i : ℕ) := (a.quick i).isNone
def spent := a.used+rank a.ties 32
def suffix (i : ℕ) := p.start a.row+3*(a.used+rank a.ties i)+p.reserve
def coin (i j : ℕ) := (a.tape (a.suffix i+j)).val

def exactTest (i : ℕ) :=
  let u := Resolve.Coin.value (a.offer i).top.val (a.coin i 0) (a.coin i 1) (a.coin i 2)
  decide (u < Geometric.resolve (.white (a.distance i) p.s.sigma) (a.offer i).b)

def accept (i : ℕ) := (a.quick i).getD (a.exactTest i)
def slot (i : ℕ) := a.made+rank a.accept i
def count := a.slot 32

def next : Round p := {a with index := a.index+1, used := a.spent, made := a.count}

structure Valid : Prop where
  active : a.row*128 < p.s.coords
  index : a.index < p.s.sampling.whiteRounds
  used : a.used ≤ p.s.sampling.whiteTies
  made : a.made < p.need a.row

structure Result where
  status : ℕ
  atSlot : ℕ → ℕ

def failed : Result := ⟨1,fun _ => 0⟩
def ready : Result := ⟨0,fun _ => 0⟩

def put (tail : Result) : Result :=
  ⟨tail.status,fun i => if i < a.count then (a.offer (pick a.accept (i-a.made))).value
                       else tail.atSlot i⟩

/-- Even a last partial ballot consumes every required comparison triple.
An overflow discards the entire ballot and clears the unfinished suffix. -/
def run : ℕ → Round p → Result
  | 0,_ => failed
  | n+1,a =>
    if p.s.sampling.whiteTies < a.spent then failed
    else a.put (if p.need a.row ≤ a.count then ready else run n a.next)

theorem run_status (n : ℕ) (a : Round p) : (run n a).status ≤ 1 := by
  induction n generalizing a with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run]
    split
    · exact le_rfl
    unfold put
    split
    · exact Nat.zero_le _
    · exact ih _

theorem value_lt (i : ℕ) : (a.offer i).value < 2^64 := (Candidate.sample_bound ..).2

theorem distance_lt (i : ℕ) : a.distance i < 2^64 := Signed.magnitude_lt (a.value_lt i)

theorem run_lt (n : ℕ) (a : Round p) (i : ℕ) : (run n a).atSlot i < 2^64 := by
  induction n generalizing a with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    rw [run]
    split
    · exact Nat.two_pow_pos _
    unfold put
    dsimp only
    split
    · exact a.value_lt _
    split
    · exact Nat.two_pow_pos _
    · exact ih _

theorem saved {i : ℕ} (hi : i < 32) (ok : a.accept i = true) (r : Result) :
    (a.put r).atSlot (a.slot i) = (a.offer i).value := by
  have h : a.slot i < a.count := Nat.add_lt_add_left (rank_lt_rank ok hi) _
  simp only [put,ite_eq_left h]
  simp only [slot,Nat.add_sub_cancel_left,pick_eq hi ok]

end Round

def Plan.initial (p : Plan) (tape : WordTape) (k : ℕ) : Round p := ⟨tape,k,0,0,0⟩
def Plan.row (p : Plan) (tape : WordTape) (k : ℕ) :=
  Round.run p.s.sampling.whiteRounds (p.initial tape k)
def Plan.word (p : Plan) (tape : WordTape) (j : ℕ) :=
  (p.row tape (j/128)).atSlot (j%128)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
