import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteAccept
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteExit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteWriteSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteTrace

/-!
# Accepted lanes write the compacted row in order

A full ballot can find more samples than the remaining space. Each
store is indexed by the rank of its own accepting lane, and the guard
at instruction 2226 limits the store to the remaining words.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12 Stream
open Entry (Params Id machine lane)

variable {p : Params} {a : Round p} {t t' : Id p} {s z : Thread} {M N : Mem}
  {i j : ℕ} {l : Loc} {out : ℕ → ℤ}

noncomputable def indexOf (a : Round p) (i : ℕ) := a.made + Batch.rank a.votes i

noncomputable def storeAt (a : Round p) (t : Id p) : Loc → Prop :=
  fun l => a.votes (lane t) = true ∧ a.indexOf (lane t) < 128 ∧
    p.draw.field 8 (a.row*128+a.indexOf (lane t)) l

noncomputable def stores (a : Round p) (q : Params) : Loc → Prop :=
  fun l => ∃ i, a.made ≤ i ∧ i < a.count ∧ i < 128 ∧ q.draw.field 8 (a.row*128+i) l

theorem index_bound (hit : a.votes i = true) (lt : i < 32) : a.indexOf i < a.count := by
  unfold indexOf count
  rw [values,Batch.length_values]
  exact Nat.add_lt_add_left (Batch.rank_lt_rank hit lt) _

theorem storeAt_stores (h : a.storeAt t l) : a.stores p l :=
  ⟨_,Nat.le_add_right _ _,index_bound h.1 (Entry.lane_lt t),h.2⟩

theorem storeAt_unique (ht : Entry.warp t = a.row) (ht' : Entry.warp t' = a.row)
    (h : a.storeAt t l) (h' : a.storeAt t' l) : t = t' := by
  have ranks := Nat.add_left_cancel (Nat.add_left_cancel (show
    a.row*128+(a.made+Batch.rank a.votes (lane t)) =
    a.row*128+(a.made+Batch.rank a.votes (lane t')) from Buffer.unique h.2.2 h'.2.2))
  have lanes := Batch.rank_injective h.1 h'.1 ranks
  exact Entry.thread_unique (by rw [Entry.thread_eq,Entry.thread_eq,ht,ht',lanes])

theorem stores_iff (hb : a.row < 2*p.blocks) :
    a.stores p l ↔ ∃ t : Id p, Entry.warp t = a.row ∧ a.storeAt t l := by
  constructor
  · rintro ⟨i,lo,hi,fit,field⟩
    have lt : i-a.made < (Batch.values a.requests a.extra).length := by
      change i < a.made + (Batch.values a.requests a.extra).length at hi
      omega
    obtain ⟨j,⟨lj,hj,e⟩,_⟩ := Batch.existsUnique_lane_values lt
    obtain ⟨t,ht,hj'⟩ := Exit.lane_exists (p := p) hb lj
    have atI : a.indexOf (lane t) = i := by
      rw [indexOf,hj',votes,e,Nat.add_sub_of_le lo]
    refine ⟨t,ht,?_,?_⟩
    · rw [hj']
      exact Batch.votes_of_reply hj
    · rw [atI]
      exact ⟨fit,field⟩
  · rintro ⟨t,_,h⟩
    exact storeAt_stores h

theorem guard_eq (a : Round p) (hi : i < 32) :
    Write.Stores (!(a.votes i)).toNat a.made (Ballot.mask a.votes) (2^i-1) ↔
      a.votes i = true ∧ a.indexOf i < 128 := by
  rw [Write.Stores,below _ hi.le,indexOf]
  cases a.votes i <;> simp
  omega

theorem slot_eq (a : Round p) (hi : i < 32) :
    Write.slot (a.row*128) a.made (Ballot.mask a.votes) (2^i-1) =
      a.row*128+a.indexOf i := by
  rw [Write.slot,below _ hi.le,indexOf,Nat.add_assoc]

theorem value_eq (matchRow : a.Matches out) (hi : i < 32)
    (ok : a.votes i = true) (fit : a.indexOf i < 128) :
    out (a.indexOf i) = a.value i := by
  have e : Batch.reply a.requests a.extra i = some (a.value i) := by
    rw [a.reply,Trial.output,← a.voted,ite_eq_left ok]
    rfl
  exact (matchRow _ (Batch.rank_lt_length_values e hi) fit).trans (Batch.getElem_values e hi)

/-- Contents of a whole row in the final memory. -/
def Row (p : Params) (k : ℕ) (N : Mem) (out : ℕ → ℤ) :=
  ∀ i < 128, p.draw.initialized N 8 (k*128+i) (Lachesis.ofInt 64 (out i))

theorem Judged.put (h : a.Judged t s) (ready : Overflow.Ready p) (v : a.Valid)
    (matchRow : a.Matches out) (row : Row p a.row N out) (ok : a.votes (lane t) = true)
    (fit : a.indexOf (lane t) < 128) :
    (Ballot.accept.cast a.votes s).regs 39 =
      some (Offer.signed p.shift (a.second (lane t)).val (a.word (lane t)).val) ∧
    Store ((machine p).env t) N (.sp .global) 8
      (p.draw.addr+8*Write.slot (a.row*128) a.made (Ballot.mask a.votes) (2^lane t-1))
      (Offer.signed p.shift (a.second (lane t)).val (a.word (lane t)).val)
      (p.draw.field 8 (a.row*128+a.indexOf (lane t))) := by
  have hl := Entry.lane_lt t
  have hw := v.active
  have data := row _ fit
  rw [value_eq matchRow hl ok fit] at data
  rw [a.slot_eq hl]
  exact ⟨((Ballot.accept_cast h.ready).2.2.2 _ (by decide)).trans h.value,
    ready.store (by omega) data t⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round
