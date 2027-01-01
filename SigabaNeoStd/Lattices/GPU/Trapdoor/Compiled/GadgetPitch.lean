import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetScreen

/-!
# A complete proposal on the physical tape, up to the vote
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Pitch
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

open Geometric
open LiftFix (lo hi Yields)
open Distance (Trace)
open Distance.Trace (block enter push)
open Entry (Params Id machine coeff lane)

variable {base w e k l : ℕ} {q : Trial.Params} {d : LoopState}
  {p : Params} {t : Id p} {s : Thread} {R : WriteSet} {M N : Mem}

variable {f : Compiled.Tape}

theorem run (h : d.Ready p.base p.width q) (a : Entry.Active t)
    (tape : Read.Tape p f) (hr : ∀ i l, p.coins.field 8 i l → R l)
    (hk : k+q.step ≤ Read.stop p) (hs : Abs s 313 (Context.ballot t d q k)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 505 (Screen.offered t d q k (Read.prefixAt p q f (coeff t) k (lane t))) := by
  obtain ⟨x,l,hx⟩ := Read.read (N := N) h a tape hr hk hs
  obtain ⟨y,m,hy⟩ := Offer.run (R := R) (M := (machine p).init) (N := N) h hx
  obtain ⟨z,n,hz⟩ := Screen.run (R := R) (M := (machine p).init) (N := N) h hy
  exact ⟨z,l.before (m.before n),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Pitch
