import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Online
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ProposalCache
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteLift

/-!
# The gadget launch on the arrays left by the proposal stage

The draw buffer of the gadget launch is the proposal buffer of the
earlier launches. The signed words of the white draw come first,
followed by the inverse public product. Both arrive through
recorded handoffs. The launch conditions then mention only the layout,
the tape, the target words and the cleared output status. The accepted
status comes from the preceding decision.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Online
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Transform SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
open Gadget.Entry (Params)

noncomputable section

/-- The launch of the gadget kernel on an accepted proposal. The words of
the proposal and of its public product are supplied by separate handoffs. -/
structure Input (p : Params) (f : Compiled.Tape) (u : Target) : Prop where
  bounded : Gadget.Entry.Bounded p
  target : p.target.Fits p.heap (4*Gadget.Entry.degree)
  draw : p.draw.Fits p.heap (Gadget.Entry.proposalBytes p.width)
  work : p.work.Fits p.heap (Gadget.Post.span p)
  out : p.out.Fits p.heap (Gadget.Status.outBytes p.width)
  work_addr : p.work.addr < 2^64
  separate : Gadget.Space.Separate p
  blocks : p.blocks = 128
  tape : Gadget.Read.Tape p f
  targets : ∀ i : Fin 1024,
    p.target.initialized (Gadget.Entry.machine p).init 4 i.val (u.coeffs i).val
  cleared : p.out.initialized (Gadget.Entry.machine p).init 4 (WorkLayout.ap p.width) 0

/-- The fields that the launch reads, as functions of the proposal. -/
def values (b : ℕ) {w : ℕ} (pub : Public w) (u : Target) (x : Generated.Coordinates w) : Gadget.Values where
  target i := (u.coeffs (Fin.ofNat 1024 i)).val
  ap i := ((ap b pub x).coeffs (Fin.ofNat 1024 i)).val
  status := 0
  noise i := (Finish.proposalWord x i % 2^64).toNat

variable {p : Params} {pub : Public p.width} {x : Generated.Coordinates p.width}
  {u : Target} {f : Compiled.Tape} {src cache : Buffer} {M N : Mem}

private theorem index (i : Fin 1024) : Fin.ofNat 1024 i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem operands {b w : ℕ} {pub : Public w} {x : Generated.Coordinates w} :
    Gadget.Operands b (values b pub u x) pub u x where
  status := rfl
  target i := congrArg (fun k => (u.coeffs k).val) (index i)
  ap i := congrArg (fun k => ((ap b pub x).coeffs k).val) (index i)
  noise j i := by
    change (Finish.proposalWord x _ % 2^64).toNat = _
    rw [Finish.proposalWord_at,Finish.atOffset]
    rfl

theorem proposal (words : White.Words src M x)
    (feed : src.Feeds M p.draw (Gadget.Entry.machine p).init 8 ((136+p.width)*1024) 0 0) :
    Finish.Proposal p.draw (Gadget.Entry.machine p).init x := by
  intro r k
  have at_ := Finish.upper_val (w := p.width) r k
  have word := feed.atZero (by omega) (words (Finish.offset (w := p.width) (.inl r) k).val (by omega))
  rw [Finish.proposalWord_at,Finish.atOffset,at_,
    show k.val+1024*r.val = r.val*1024+k.val by omega] at word
  exact word

theorem ready (h : Input p f u)
    (accepted : p.draw.initialized (Gadget.Entry.machine p).init 4 (WorkLayout.drawStatus p.width) 0)
    (words : White.Words src M x)
    (feed : src.Feeds M p.draw (Gadget.Entry.machine p).init 8 ((136+p.width)*1024) 0 0)
    (product : ProposalCache.Cached p.base cache N pub x)
    (link : cache.Feeds N p.draw (Gadget.Entry.machine p).init 4 1024 0 (WorkLayout.ap p.width)) :
    Gadget.Ready p f (values p.base pub u x) where
  input := {
    admit := h.tape.admit
    bounded := h.bounded
    target := h.target
    draw := h.draw
    targets := fun i hi => by
      change p.target.initialized _ 4 i (u.coeffs (Fin.ofNat 1024 i)).val
      rw [show Fin.ofNat 1024 i = ⟨i,hi⟩ from index ⟨i,hi⟩]
      exact h.targets ⟨i,hi⟩
    status := accepted
    row := fun i hi => by
      change p.draw.initialized _ 4 _ ((ap p.base pub x).coeffs (Fin.ofNat 1024 i)).val
      rw [show Fin.ofNat 1024 i = ⟨i,hi⟩ from index ⟨i,hi⟩]
      exact link.read (i := i) hi (by
        rw [Nat.zero_add]
        exact product ⟨i,hi⟩) }
  tape := h.tape
  separate := h.separate
  residues := fun _ k _ => ZMod.val_lt ((ap p.base pub x).coeffs (Fin.ofNat 1024 k))
  noise := fun j hj k hk => by
    have lt : Gadget.Entry.rows+k+1024*j < (136+p.width)*1024 := by
      unfold Gadget.Entry.degree at hk
      unfold Gadget.Entry.rows
      omega
    exact feed.atZero lt (words _ lt)
  work := h.work
  out := h.out
  work_addr := h.work_addr
  blocks := h.blocks
  zero := (Gadget.Status.status_has _ _).mpr h.cleared

/-- The typed launch conditions follow from the bytes handed over. -/
theorem handoff (h : Input p f u)
    (accepted : p.draw.initialized (Gadget.Entry.machine p).init 4 (WorkLayout.drawStatus p.width) 0)
    (words : White.Words src M x)
    (feed : src.Feeds M p.draw (Gadget.Entry.machine p).init 8 ((136+p.width)*1024) 0 0)
    (product : ProposalCache.Cached p.base cache N pub x)
    (link : cache.Feeds N p.draw (Gadget.Entry.machine p).init 4 1024 0 (WorkLayout.ap p.width)) :
    ∃ a, Gadget.Ready p f a ∧ Gadget.Operands p.base a pub u x ∧
      Finish.Proposal p.draw (Gadget.Entry.machine p).init x :=
  ⟨_,ready h accepted words feed product link,operands,proposal words feed⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Online
