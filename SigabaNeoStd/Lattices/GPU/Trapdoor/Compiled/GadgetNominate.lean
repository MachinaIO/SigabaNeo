import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCollect
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetProposal

/-!
# The nomination of one round of a scalar draw by an octet

`GadgetProposal` states the first half of a round of either scalar draw for one lane.
This file joins the eight lanes of a coefficient over that half, uniformly in the draw `d`.

* `forward` joins the lanes at the shuffles of the high half, the low half and the test of
  the candidate of the winner `w`. It reduces the remainder of the kernel from the
  selection of the winner to the remainder from `d.Sent`.
* `nominate` runs the proposal of every lane from `d.Start c`, joins the lanes at the
  ballot and selects the first voting lane `w` of the group. Without a vote the remainder
  is the one of the next round at the cursor `c+8`. With a vote it is the one from
  `d.Sent` after the relay of the winner.

No lane writes memory, so the memory `M` is the same on both sides.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine coeff lane Active)

namespace Draw

variable {p : Params} {k c w : ℕ} {g : Octet.Goal p k} {M : Mem} {f : ℕ → Word64}

/-- The lanes past the selection of a winner exchange both halves of its candidate and its
test. The remainder of the kernel from the selection follows from the remainder from
`d.Sent`. -/
theorem forward (d : Draw) (hw : w < 8) (tail : Octet.Complete g M (d.Sent f c w)) :
    Octet.Complete g M (d.Selected f c w) := by
  have test : Octet.Complete g M (fun (t : Id p) z =>
      d.relay.test.Ready (d.codes f) w (k%4) (lane t) z ∧
        d.Sent f c w t (d.relay.test.cast (d.codes f) w z)) :=
    tail.shuffle d.test_code hw fun _ _ _ h => h
  have packed : Octet.Complete g M
      (Shuffle.Moved d.relay.low (Relay.lo (Vote.value d.param f)) w
        (Shuffle.Moved d.relay.high (Relay.hi (Vote.value d.param f)) w
          (d.Selected (p := p) f c w))) := by
    refine test.plain ?_
    rintro t _ ht ⟨_,⟨s,hs,rfl⟩,rfl⟩
    exact (d.send (R := g.read t) (M := M) ht hw hs).2.2
  have low : Octet.Complete g M
      (Shuffle.Moved d.relay.high (Relay.hi (Vote.value d.param f)) w
        (d.Selected (p := p) f c w)) := by
    refine packed.meet (.shuffle d.low_code hw ?_)
    rintro t _ ht ⟨s,hs,rfl⟩
    exact (d.send (R := g.read t) (M := M) ht hw hs).2.1
  refine low.meet (.shuffle d.high_code hw ?_)
  intro t s ht hs
  exact (d.send (R := g.read t) (M := M) ht hw hs).1

/-- One round of a draw up to the relay of its winner. Every lane of the octet reads its
tape word and proposes, the lanes vote, and the first voting lane `w` is selected. Without
a vote the next round starts eight words further. Otherwise the candidate and the test of
the winner are relayed to every lane. -/
theorem nominate (d : Draw) {tape : Compiled.Tape} (hc : c < Read.attempts)
    (hk : k < Entry.degree) (data : Read.Tape p (fun j => (tape j).val))
    (rd : ∀ t : Id p, coeff t = k → ∀ i l, p.coins.field 8 i l → g.read t l)
    (agree : ∀ i l, p.coins.field 8 i l → (machine p).init l = M l)
    (e : Lanes.first (Lanes.ballot
      (Vote.votes d.param (fun j => Column.words tape k (c+j))) 8) 8 = w)
    (tail : Octet.Complete g M (if w = 8 then d.Start (c+8)
      else d.Sent (fun j => Column.words tape k (c+j)) c w)) :
    Octet.Complete g M (d.Start c) := by
  have hw : w ≤ 8 := e ▸ (Lanes.first_spec _ 8).1
  have chosen : Octet.Complete g M (fun (t : Id p) y =>
      if w = 8 then d.Start (c+8) t y
      else d.Selected (fun j => Column.words tape k (c+j)) c w t y) := by
    by_cases h : w = 8
    · simp only [ite_eq_left h] at tail ⊢
      exact tail
    · simp only [ite_eq_right h] at tail ⊢
      exact d.forward (Nat.lt_of_le_of_ne hw h) tail
  have voted : Octet.Complete g M
      (Ballot.Voted d.ballot (Vote.votes d.param (fun j => Column.words tape k (c+j)))
        (Ballot.octet k) (d.Offered (p := p) (fun j => Column.words tape k (c+j)) c)) := by
    refine chosen.plain ?_
    rintro t _ ht ⟨s,hs,rfl⟩
    exact d.select (R := g.read t) (M := M) hc ht e hs
  have offered : Octet.Complete g M
      (d.Offered (p := p) (fun j => Column.words tape k (c+j)) c) :=
    voted.meet (.vote d.ballot_code fun _ _ ht h => d.vote ht h)
  refine offered.plain ?_
  intro t s ht hs
  exact d.offer (R := g.read t) (M := M) (show coeff t < Entry.degree from ht.symm ▸ hk)
    data hc ht (rd t ht) agree hs

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
