import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteMemory

/-!
# The two warp-wide ballots, with their ordinary per-lane prefixes

A store can be followed immediately by its lane's next proposal. The
first ballot joins those lanes. The second also joins the exact comparison
paths, including every legal value of the clobbered carry register.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (Params Id machine lane)
open Ballot (warpOf)
open Choice (FiniteLane)

variable {p : Params} {a : Round p} {x : State (Id p)} {M N : Mem} {W : WriteSet}
    {out : ℕ → ℤ} {t : Id p} {v : Id p → Thread}

noncomputable def Tied (a : Round p) (t : Id p) :=
  Ballot.Voted Ballot.tie a.ties a.Offered t

noncomputable def Accepted (a : Round p) (t : Id p) :=
  Ballot.Voted Ballot.accept a.votes a.Judged t

def Enter (a : Round p) (t : Id p) (z : Thread) := Abs z 25 (a.regs t)

/-- A phase has a finite set of possible final states per lane. -/
def Phase (p : Params) (k : ℕ) (W : WriteSet) (x : State (Id p)) (N : Mem)
    (H : Id p → Thread → Prop) :=
  ∃ F : Id p → Thread → Prop, (∀ t, Entry.warp t = k → Set.Finite {s | F t s}) ∧
    (∀ t s, Entry.warp t = k → F t s → H t s) ∧
    Choice.Run (machine p) (warpOf k) 1 (inputs p k) W x N F

theorem ask (h : Setup p a.tape) (valid : a.Valid) (hb : a.row < 2*p.blocks)
    (im : Image p a.row out x.mem)
    (pre : LaneSet (machine p) (warpOf a.row) (inputs p a.row) W x x.mem a.Enter)
    (free : ∀ l, W l → ¬inputs p a.row l) :
    Phase p a.row W x x.mem a.Tied := by
  obtain ⟨wr,d,go⟩ := pre
  refine Ballot.collect (H := a.Offered) (f := a.ties) (x := x)
    (Ballot.tie_code h.input.bounded.plain) hb (fun _ => inputs p a.row) wr (fun _ _ _ => id)
    d.cover ?_ ?_ (fun _ _ _ m => m.ready) (fun _ _ _ => rfl)
  · rintro t u ht hu l a' (b|b)
    · exact (free l (d.sub ht a') b).elim
    · exact d.unique t u ht hu l a' b
  · intro t ht
    obtain ⟨y,path,e⟩ := go t ht
    obtain ⟨z,fetch,hz⟩ := offer (R := source p) (N := x.mem) h.radix h.input valid ht
      (fun l m => ⟨_,m⟩) (fun _ l m => ⟨_,m⟩) e
    have read : Lane (machine p) t (source p) x.mem x.mem y z blank :=
      Spec.change fetch ⟨fun _ _ => rfl,fun l r => im.same l (.inl r)⟩
        ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    have load : Lane (machine p) t (inputs p a.row) x.mem x.mem y z blank :=
      Spec.inputs read (fun _ r => .inl (.inl r))
    exact FiniteLane.plain (path.after load (fun _ hw => free _ (d.sub ht hw))) hz

theorem decideAll (h : Setup p a.tape) (valid : a.Valid) (hb : a.row < 2*p.blocks)
    (fit : a.spent ≤ 24) (im : Image p a.row out M)
    (start : ∀ l, ¬a.changed l → M l = N l)
    (endMem : ∀ t : Id p, warpOf a.row t → ∀ l, a.writes t l → a.updated t M l = N l)
    (pre : ∀ t, Entry.warp t = a.row → a.Tied t (v t)) :
    Phase p a.row a.changed ⟨v,M⟩ N a.Accepted := by
  refine Ballot.collect (H := a.Judged) (f := a.votes) (x := ⟨v,M⟩)
    (Ballot.accept_code h.input.bounded.plain) hb reads a.writes ?_ a.scratchOwners.cover
    (fun _ _ _ _ _ => private_free) ?_ (fun _ _ _ m => m.ready) (fun l _ => start l)
  · rintro t ht l (coin|own)
    · exact .inl (.inl coin)
    · exact .inr ⟨_,ht,own⟩
  · intro t ht
    obtain ⟨s,hs,e⟩ := pre t ht
    change FiniteLane _ _ _ M N (v t) _ _
    rw [e]
    exact (hs.judge h.input valid ht fit (fun l hl => im.same l (.inl hl))).change
      (endMem t ht)

theorem saveAll (h : Setup p a.tape) (valid : a.Valid) (hb : a.row < 2*p.blocks)
    (fit : a.spent ≤ 24) (matchRow : a.Matches out) (im : Image p a.row out M)
    (pre : ∀ t, Entry.warp t = a.row → a.Accepted t (v t)) :
    LaneSet (machine p) (warpOf a.row) (inputs p a.row) (a.stores p) ⟨v,M⟩ M a.Continue := by
  refine ⟨a.storeAt,⟨fun _ => stores_iff hb,fun _ _ ht hu _ => storeAt_unique ht hu⟩,?_⟩
  intro t ht
  obtain ⟨s,hs,e⟩ := pre t ht
  have path := hs.save (M := M) (R := inputs p a.row) h.output valid ht fit matchRow im.row
  rw [← e] at path
  exact path

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round
