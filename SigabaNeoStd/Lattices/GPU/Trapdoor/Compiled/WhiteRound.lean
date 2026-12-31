import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteRanks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteTrial
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteBallotSites

/-!
# One round of proposals and its two masks

The first mask assigns suffix triples. The second mask assigns output
indices. Both count earlier lanes in increasing hardware lane order. A
candidate has one tape word, or two for a radix with a shift above zero.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12 Stream
open Entry (Params Id)

/-- A warp of the launch `p` at the head of a ballot. -/
structure Round (p : Params) where
  tape : Tape
  row : ℕ
  index : ℕ
  used : ℕ
  made : ℕ

namespace Round

variable {p : Params} {t : Id p}

structure Valid (a : Round p) : Prop where
  active : a.row < p.warps
  iter : a.index < 24
  room : a.used ≤ 24
  short : a.made < 128

variable (a : Round p)

/-- The words of candidate `i` of the remaining rounds, 32 per round. -/
def cand (i : ℕ) : Words64 (Geometric.stepWords (Geometric.whiteHalf p.base)) :=
  proposal p.base a.tape a.row (a.index*32+i)

/-- The first word of a candidate. -/
def word (i : ℕ) : Word64 := Geometric.firstWord (a.cand i)

/-- The second word of a candidate, or zero for a candidate of one word. -/
def second (i : ℕ) : Word64 := Geometric.extraWord (a.cand i)

noncomputable def requests (i : ℕ) := Trial.ask p.shift (a.second i) (a.word i)

def extra (j : ℕ) := suffix p.shift a.tape a.row (a.used+j)

noncomputable def ties := Batch.tied a.requests

noncomputable def offset (i : ℕ) := Batch.rank a.ties i

noncomputable def coins (i : ℕ) := a.extra (a.offset i)

noncomputable def spent := a.used + Batch.need a.requests

noncomputable def votes := Batch.votes a.requests a.extra

noncomputable def values := Batch.values a.requests a.extra

noncomputable def count := a.made + a.values.length

noncomputable def next : Round p :=
  { a with index := a.index+1, used := a.spent, made := a.count }

/-- The request of the compiled candidate is the one that the shared reader
issues on the same words. -/
theorem read (hb : 2 ≤ p.base) (i : ℕ) :
    a.requests i = (Geometric.whiteSlot hb).read (a.cand i) :=
  (Trial.slot hb p.shift_le (Candidate.half_eq hb) (a.cand i)).symm

theorem cand_next (i : ℕ) : a.next.cand i = a.cand (32+i) := by
  unfold cand next
  congr 1
  change (a.index+1)*32+i = a.index*32+(32+i)
  omega

theorem word_eq (ht : Entry.warp t = a.row) :
    a.word (Entry.lane t) = a.tape (Entry.word t a.index) := by
  rw [word,cand,← ht]
  exact proposal_word a.tape t a.index

theorem second_eq (hb : 2 ≤ p.base) (two : p.shift ≠ 0) (ht : Entry.warp t = a.row) :
    a.second (Entry.lane t) = a.tape (Entry.second t a.index) := by
  rw [second,cand,← ht]
  exact proposal_second hb two a.tape t a.index

/-- The outcome of the filter on the words of a candidate. -/
noncomputable def verdict (i : ℕ) : Option Bool :=
  Offer.verdict p.shift (a.second i).val (a.word i).val

/-- The integer that a candidate proposes. -/
def value (i : ℕ) : ℤ := Candidate.valueOf p.shift (a.second i).val (a.word i).val

theorem tied (i : ℕ) : a.ties i = (a.verdict i).isNone := by
  simp only [ties,Batch.tied,requests,Trial.ask_result,verdict]

theorem need (i : ℕ) (hi : i < 32) (tie : a.verdict i = none) :
    a.used + a.offset i < a.spent := by
  have yes : a.ties i = true := by rw [a.tied,tie]; rfl
  exact Nat.add_lt_add_left (Batch.rank_lt_rank yes hi) _

theorem reply (i : ℕ) :
    Batch.reply a.requests a.extra i =
      Trial.output p.shift (a.second i) (a.word i) (a.coins i) := by
  unfold Batch.reply
  change ((Trial.ask p.shift (a.second i) (a.word i)).result (a.coins i)).1 = _
  rw [Trial.ask_result]

theorem voted (i : ℕ) :
    a.votes i = Trial.accepted p.shift (a.second i) (a.word i) (a.coins i) := by
  rw [votes,Batch.votes,reply,Trial.output]
  cases Trial.accepted p.shift (a.second i) (a.word i) (a.coins i) <;> rfl

theorem ties_total : a.used + Tie.count (Ballot.mask a.ties) = a.spent := by
  rw [Tie.count,Ballot.total]
  rfl

theorem votes_total : a.made + Tie.count (Ballot.mask a.votes) = a.count := by
  rw [Tie.count,Ballot.total,count,values,Batch.length_values]
  rfl

theorem below (f : ℕ → Bool) {i : ℕ} (hi : i ≤ 32) :
    Tie.count (Ballot.mask f &&& (2^i-1)) = Batch.rank f i := Ballot.rank_eq f hi

theorem triple {i : ℕ} (hi : i ≤ 32) :
    Tie.triple (a.row*White.row p.shift+reserve p.shift) a.used (Ballot.mask a.ties)
        (2^i-1) =
      a.row*White.row p.shift+reserve p.shift+3*(a.used + a.offset i) := by
  rw [Tie.triple,below _ hi]
  rfl

variable {a}

theorem Valid.next (h : a.Valid) (room : a.spent ≤ 24) (short : a.count < 128)
    (iter : a.index+1 < 24) : a.next.Valid :=
  ⟨h.active,iter,room,short⟩

theorem Valid.active_lane (h : a.Valid) (ht : Entry.warp t = a.row) : Entry.Active t := by
  rw [Entry.Active,ht]
  exact h.active

end Round

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
