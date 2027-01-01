import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetOffer
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetInterval
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFilterSites

/-!
# Running the filter and exposing the fields used by the ballot and resolver
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Screen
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

open Sum.DecisionFirst.FP (code look_mem)
open White.Offer (lead look_cons)
open White.Candidate (bucketOf)

variable {r : Trial.Prefix}

noncomputable def offered (t : Id p) (d : LoopState) (q : Trial.Params) (k : ℕ)
    (r : Trial.Prefix) : SymRegs :=
  (437,u (if Trial.verdict q r = some false then 0 else 1))::
    (307,u (code (Trial.verdict q r)))::(Offer.fields q r ++ Context.ballot t d q k)

theorem below : ∀ a ∈ Offer.fields q r ++ Context.ballot t d q k, a.1 ≠ 307 ∧ a.1 ≤ 336 := by
  simp [Offer.fields,push,Candidate.result,Context.ballot,Context.kept,Context.steady,Context.fixed,
    Context.complete,Context.destination,Entry.initial]

theorem run (h : d.Ready p.base p.width q) (hs : Abs s 396 (Offer.proposed t d q k r)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 505 (offered t d q k r) := by
  have hd := h.valid.distance_lt r
  obtain ⟨y,l,hy⟩ := Interval.run (R := R) (M := M) (N := N) (Entry.code t)
    h.bits h.valid.scale hd h.valid.first h.valid.second (by
      simp [Offer.proposed,Offer.fields,push,Candidate.result,Context.ballot,Context.kept,
        Context.steady,Context.fixed,Context.complete,Context.destination,Entry.initial,Interval.written])
    hs (by live)
  obtain ⟨z,σ,m,hz,V,K⟩ := Filter.evaluate (R := R) (M := M) (N := N) (Entry.code t) (Entry.window t)
    h.valid.scale hd h.valid.first h.valid.second (White.Candidate.bucketOf_le r.1.val)
    (lead r.1.val) hy (by live)
  refine ⟨z,l.before m,hz.sub ?_⟩
  intro i v e
  rcases look_cons e with ⟨rfl,rfl⟩|e
  · exact V.1
  rcases look_cons e with ⟨rfl,rfl⟩|e
  · exact V.2.1
  obtain ⟨a,ha,rfl⟩ := look_mem e
  have ⟨ne,lt⟩ := below a ha
  rw [K _ ne (.inl (by omega))]
  simp only [Interval.computed,push,Offer.proposed]
  rw [White.Entry.look_skip (by omega),White.Entry.look_skip (by omega),
    White.Entry.look_skip ne.symm]
  exact e

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Screen
