import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteRanks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteTrial
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteBallotSites

/-!
# One round of proposals and its two masks

The first mask assigns suffix triples. The second mask assigns output
indices. Both count earlier lanes in increasing hardware lane order.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12 Stream
open Entry (Params Id)

structure Round where
  tape : Tape
  row : ℕ
  index : ℕ
  used : ℕ
  made : ℕ

namespace Round

structure Valid (a : Round) : Prop where
  active : a.row < 1336
  iter : a.index < 24
  room : a.used ≤ 24
  short : a.made < 128

variable {p : Params} {t : Id p} (a : Round)

def word (i : ℕ) := a.tape (a.row*840+a.index*32+i)
noncomputable def requests (i : ℕ) := Trial.ask (a.word i)
def extra (j : ℕ) := suffix a.tape a.row (a.used+j)
noncomputable def ties := Batch.tied a.requests
noncomputable def offset (i : ℕ) := Batch.rank a.ties i
noncomputable def coins (i : ℕ) := a.extra (a.offset i)
noncomputable def spent := a.used + Batch.need a.requests
noncomputable def votes := Batch.votes a.requests a.extra
noncomputable def values := Batch.values a.requests a.extra
noncomputable def count := a.made + a.values.length
noncomputable def next : Round :=
  { a with index := a.index+1, used := a.spent, made := a.count }

theorem read {b : ℕ} (hb : 2 ≤ b) (half : Geometric.whiteHalf b = 2^21) (i : ℕ) :
    a.requests i = (Geometric.whiteSlot hb).read (fun _ => a.word i) :=
  (Trial.slot hb half (fun _ => a.word i)).symm

theorem word_eq (ht : Entry.warp t = a.row) :
    a.word (Entry.lane t) = a.tape (Entry.word t a.index) := by
  rw [word,Entry.word,ht]

theorem tied (i : ℕ) : a.ties i = (Offer.verdict (a.word i).val).isNone := by
  simp only [ties,Batch.tied,requests,Trial.ask_result]

theorem need (i : ℕ) (hi : i < 32) (tie : Offer.verdict (a.word i).val = none) :
    a.used + a.offset i < a.spent := by
  have yes : a.ties i = true := by rw [a.tied,tie]; rfl
  exact Nat.add_lt_add_left (Batch.rank_lt_rank yes hi) _

theorem reply (i : ℕ) :
    Batch.reply a.requests a.extra i = Trial.output (a.word i) (a.coins i) := by
  unfold Batch.reply
  change ((Trial.ask (a.word i)).result (a.coins i)).1 = _
  rw [Trial.ask_result]

theorem voted (i : ℕ) : a.votes i = Trial.accepted (a.word i) (a.coins i) := by
  rw [votes,Batch.votes,reply,Trial.output]
  cases Trial.accepted (a.word i) (a.coins i) <;> rfl

theorem ties_total : a.used + Tie.count (Ballot.mask a.ties) = a.spent := by
  rw [Tie.count,Ballot.total]
  rfl

theorem votes_total : a.made + Tie.count (Ballot.mask a.votes) = a.count := by
  rw [Tie.count,Ballot.total,count,values,Batch.length_values]
  rfl

theorem below (f : ℕ → Bool) {i : ℕ} (hi : i ≤ 32) :
    Tie.count (Ballot.mask f &&& (2^i-1)) = Batch.rank f i := Ballot.rank_eq f hi

theorem triple {i : ℕ} (hi : i ≤ 32) :
    Tie.triple (a.row*840+768) a.used (Ballot.mask a.ties) (2^i-1) =
      a.row*840+768+3*(a.used + a.offset i) := by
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
