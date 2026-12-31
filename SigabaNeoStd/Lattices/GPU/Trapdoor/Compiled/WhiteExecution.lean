import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhitePhases

/-!
# Execution through successive ballots of one white warp

The state of a lane at a ballot may depend on the scheduling of its
private comparison. Its scratch writes and the final output do not.
The prefix of the output already produced by earlier rounds is framed.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open Entry (Params Id machine lane)
open Ballot (warpOf)

variable {p : Params} {a : Round} {M : Mem} {W : WriteSet}
    {H : Id p → Thread → Prop} {out : ℕ → ℤ} {n cap : ℕ} {result : Id p → ℕ}

/-- From any register state satisfying the phase predicate, this warp
finishes the row, touching only its own private frames, the remaining
output coordinates and the shared atomic status. -/
def Complete (p : Params) (k n cap : ℕ) (result : Id p → ℕ) (M : Mem)
    (H : Id p → Thread → Prop) : Prop :=
  ∃ (U : WriteSet) (N : Mem), (∀ l, U l → privateBytes p k l) ∧
    (∀ l, ¬U l → M l = N l) ∧
    ∀ v : Id p → Thread, (∀ t, Entry.warp t = k → H t (v t)) →
      Maximum.Run (machine p) (warpOf k) 1 (Overflow.status p) cap result
        (inputs p k) (fun l => U l ∨ Exit.tail p k n l) ⟨v,M⟩ N

theorem fromEnter (h : Setup p a.tape) (valid : a.Valid) (hb : a.row < 2*p.blocks)
    (im : Image p a.row out M)
    (pre : ∀ v : Id p → Thread, (∀ t, Entry.warp t = a.row → H t (v t)) →
      LaneSet (machine p) (warpOf a.row) (inputs p a.row) W ⟨v,M⟩ M a.Enter)
    (split : (fun l => W l ∨ Exit.tail p a.row a.made l) = Exit.tail p a.row n)
    (tail : Complete p a.row a.made cap result M a.Tied) :
    Complete p a.row n cap result M H := by
  obtain ⟨U,N,priv,kept,run⟩ := tail
  have writes : ∀ l, W l → Exit.tail p a.row n l := fun l w => by
    rw [← split]
    exact .inl w
  refine ⟨U,N,priv,kept,fun v e => ?_⟩
  obtain ⟨F,fin,sub,q⟩ := ask (x := ⟨v,M⟩) h valid hb im (pre v e)
    (fun l m => h.free l (writes l m))
  have eq : (fun l => U l ∨ Exit.tail p a.row n l) =
      (fun l => W l ∨ U l ∨ Exit.tail p a.row a.made l) := by
    rw [← split]
    exact funext fun _ => propext or_left_comm
  rw [eq]
  exact Maximum.Run.afterChoice q fin (fun l w => Exit.tail_apart valid.active (writes l w))
    (fun z hz => run z (fun t ht => sub t _ ht (hz t ht))) (fun _ _ _ => rfl)
    (fun l _ no => kept l (fun u => no (.inl u)))

theorem toAccept (h : Setup p a.tape) (valid : a.Valid) (hb : a.row < 2*p.blocks)
    (fit : a.spent ≤ 24) (im : Image p a.row out M)
    (tail : ∀ N, Image p a.row out N → Complete p a.row a.made cap result N a.Accepted) :
    Complete p a.row a.made cap result M a.Tied := by
  obtain ⟨N,start,memory⟩ := (a.scratchOwners p).combine M (fun t => a.updated t M)
  obtain ⟨U,P,priv,kept,run⟩ := tail N
    (im.keep fun l no => start l (fun c => no (changed_sub c)))
  refine ⟨fun l => a.changed p l ∨ U l,P,fun l m => m.elim changed_sub (priv l),
    fun l no => (start l (fun w => no (.inl w))).trans (kept l (fun u => no (.inr u))),
    fun v e => ?_⟩
  obtain ⟨F,fin,sub,q⟩ := decideAll h valid hb fit im start memory e
  have eq : (fun l => (a.changed p l ∨ U l) ∨ Exit.tail p a.row a.made l) =
      (fun l => a.changed p l ∨ U l ∨ Exit.tail p a.row a.made l) :=
    funext fun _ => propext or_assoc
  rw [eq]
  exact Maximum.Run.afterChoice q fin (fun _ c => private_status (changed_sub c))
    (fun z hz => run z (fun t ht => sub t _ ht (hz t ht))) (fun l _ => start l)
    (fun l _ no => kept l (fun u => no (.inl u)))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round
