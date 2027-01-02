import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetAreas

/-! # Batched voting and broadcasts for one proposal round -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plan Octet

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000


namespace Draw
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


variable {g : Goal p a.state.row}

theorem batch (h : a.Valid) (access : Allows g) (f : Source p g.heap a.tape M)
    (hp : pos ≤ p.limit) (tail : Complete g M (Octet.At p (a.voted pos))) :
    Complete g M (Octet.At p (a.start pos)) := by
  have e : Complete g M (Octet.At p (a.voting pos)) := by
    refine Complete.meet (J:=Ballot.Voted ballotSite (a.vote pos) (octet a.state.row)
      (Octet.At p (a.voting pos))) ?_ (.vote ballot_code (fun _ _ _ => ready))
    apply tail.map
    rintro t s _ ⟨z,hz,rfl⟩
    exact vote_result hz
  apply e.plain
  intro t s ht hs
  have hc : Screen.At .gadget (p.prog g.heap) t := rfl
  obtain ⟨v,q,hv⟩ := (h.fetch f t hp (lane_lt t)).receive hs M
  obtain ⟨z,r,hz⟩ := h.prepare (M:=M) (N:=M) hc pos (lane t) _ hv
  exact ⟨z,(q.pureEnd r).read (fun l h => access.read _ ht _ (.inl h)),hz⟩

theorem broadcast (h : a.Valid) (hp : pos ≤ p.limit) (win : a.winner pos < 8)
    (tail : Complete g M (Octet.At p (a.received pos))) :
    Complete g M (Octet.At p (a.voted pos)) := by
  have flags : Complete g M (Octet.At p (a.send pos)) :=
    tail.shuffle flag_code win (fun _ _ _ hs => ⟨flagReady hs,flagCast hs⟩)
  have both : Complete g M (Octet.At p (a.bothWords pos)) :=
    flags.pure (fun t => packValue (P:=p.prog g.heap) (t:=t) rfl a pos (lane t))
  have upper : Complete g M (Octet.At p (a.upperWord pos)) :=
    both.shuffle low_code win (fun _ _ _ hs => ⟨lowerReady hs,lowerCast hs⟩)
  have nomination : Complete g M (Octet.At p (a.nominate pos)) :=
    upper.shuffle high_code win (fun _ _ _ hs => ⟨upperReady hs,upperCast hs⟩)
  exact nomination.pure fun t =>
    h.select (P:=p.prog g.heap) (t:=t) rfl hp win (lane t)

theorem judge (h : a.Valid) (access : Allows g) (f : Source p g.heap a.tape M)
    (hp : pos ≤ p.limit) (win : a.winner pos < 8)
    (fit : a.tied pos = true → a.used pos+3 ≤ p.limit)
    (tail : ∀ N, (∀ l, ¬p.workspace a.state.row l → M l = N l) →
      Complete g N (Octet.At p (a.receivedResult pos))) :
    Complete g M (Octet.At p (a.received pos)) := by
  choose image go using fun u : p.Id => h.solution f u hp win fit (lane_lt u)
  obtain ⟨N,miss,eq⟩ := (p.workOwners a.state.row).combine M image
  have after := tail N miss
  refine Complete.collect (J:=Octet.At p (a.sendResult pos))
    (L:=Shuffle.Moved sendAccept (fun j => (a.reported pos j).toNat) (a.winner pos)
      (Octet.At p (a.sendResult pos))) (B:=scratch) ?_
    (.shuffle accept_code win (fun _ _ _ => acceptReady)) ⟨access.own,miss⟩ ?_
  · apply after.map
    rintro t s ht ⟨x,hx,rfl⟩
    exact acceptCast hx
  · exact fun t s ht hs => ((go t s hs).change (eq t ht)).read (access.read t ht)
end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
