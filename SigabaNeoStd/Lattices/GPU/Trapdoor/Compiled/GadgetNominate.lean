import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCollect
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetProposal

/-!
# One ballot round of all eight lanes

Each lane offers the prefix at its position, then the group votes.
The first active lane broadcasts the candidate and its verdict.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine coeff lane Active)

namespace Draw

variable {p : Params} {k c w : ℕ} {g : Octet.Goal p k} {M : Mem} {f : ℕ → Trial.Prefix}

/-- The lanes past the selection of a winner exchange both halves of its candidate and its
test. The remainder of the kernel from the selection follows from the remainder from
`d.Sent`. -/
theorem forward (d : Draw p) (hw : w < 8) (tail : Octet.Complete g M (d.Sent f c w)) :
    Octet.Complete g M (d.Selected f c w) := by
  have test : Octet.Complete g M (fun (t : Id p) z =>
      Relay.site.test.Ready (d.codes f) w (k%4) (lane t) z ∧
        d.Sent f c w t (Relay.site.test.cast (d.codes f) w z)) :=
    tail.shuffle (Relay.test_code p.base p.width) hw fun _ _ _ h => h
  have packed : Octet.Complete g M
      (Shuffle.Moved Relay.site.low (Relay.lo (Vote.value d.param f)) w
        (Shuffle.Moved Relay.site.high (Relay.hi (Vote.value d.param f)) w
          (d.Selected (p := p) f c w))) := by
    refine test.plain ?_
    rintro t _ ht ⟨_,⟨s,hs,rfl⟩,rfl⟩
    exact (d.send (R := g.read t) (M := M) ht hw hs).2.2
  have low : Octet.Complete g M
      (Shuffle.Moved Relay.site.high (Relay.hi (Vote.value d.param f)) w
        (d.Selected (p := p) f c w)) := by
    refine packed.meet (.shuffle (Relay.low_code p.base p.width) hw ?_)
    rintro t _ ht ⟨s,hs,rfl⟩
    exact (d.send (R := g.read t) (M := M) ht hw hs).2.1
  refine low.meet (.shuffle (Relay.high_code p.base p.width) hw ?_)
  intro t s ht hs
  exact (d.send (R := g.read t) (M := M) ht hw hs).1

/-- One round of a draw up to the relay of its winner. Every lane of the octet reads its
prefix and proposes, the lanes vote, and the first voting lane `w` is selected. Without
a vote the next round starts eight prefixes further. Otherwise the candidate and the test of
the winner are relayed to every lane. -/
theorem nominate (d : Draw p) {tape : Compiled.Tape} (hc : c+d.param.step ≤ Read.stop p)
    (hk : k < Entry.degree) (data : Read.Tape p tape)
    (rd : ∀ t : Id p, coeff t = k → ∀ i l, p.coins.field 8 i l → g.read t l)
    (agree : ∀ i l, p.coins.field 8 i l → (machine p).init l = M l)
    (e : Lanes.first (Lanes.ballot
      (Vote.votes d.param (Read.prefixAt p d.param tape k c)) 8) 8 = w)
    (tail : Octet.Complete g M (if w = 8 then d.Start (c+8*d.param.step)
      else d.Sent (Read.prefixAt p d.param tape k c) c w)) :
    Octet.Complete g M (d.Start c) := by
  have hw : w ≤ 8 := e ▸ (Lanes.first_spec _ 8).1
  have chosen : Octet.Complete g M (fun (t : Id p) y =>
      if w = 8 then d.Start (c+8*d.param.step) t y
      else d.Selected (Read.prefixAt p d.param tape k c) c w t y) := by
    by_cases h : w = 8
    · simp only [ite_eq_left h] at tail ⊢
      exact tail
    · simp only [ite_eq_right h] at tail ⊢
      exact d.forward (Nat.lt_of_le_of_ne hw h) tail
  have voted : Octet.Complete g M
      (Ballot.Voted Ballot.site (Vote.votes d.param (Read.prefixAt p d.param tape k c))
        (Ballot.octet k) (d.Offered (p := p) (Read.prefixAt p d.param tape k c) c)) := by
    refine chosen.plain ?_
    rintro t _ ht ⟨s,hs,rfl⟩
    exact d.select (R := g.read t) (M := M) hc ht e hs
  have offered : Octet.Complete g M
      (d.Offered (p := p) (Read.prefixAt p d.param tape k c) c) :=
    voted.meet (.vote (Ballot.site_code p.base p.width) fun _ _ ht h => d.vote ht h)
  refine offered.plain ?_
  intro t s ht hs
  exact d.offer (R := g.read t) (M := M) (show coeff t < Entry.degree from ht.symm ▸ hk)
    data hc ht (rd t ht) agree hs

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
