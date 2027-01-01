import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetJob
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStart

/-!
# Entry to a column or an early failure in the gadget sampler
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Job
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine coeff lane)

variable {p : Params} {k : ℕ} {f : Tape} {a : Values}

/-- A lane may read the parameters of the launch. -/
private theorem params (t : Id p) (n : String) (i : ℕ) : Space.read t (.byte n none i) :=
  .inl (.inl ⟨n,i,rfl⟩)

/-- A lane may read the words of the target. -/
private theorem target (t : Id p) (i : ℕ) (l : Loc) (h : p.target.field 4 i l) :
    Space.read t l :=
  .inl (.inr (.inr (.inl ⟨i,h⟩)))

/-- A lane may read the 32-bit words of the proposal. -/
private theorem draw (t : Id p) (i : ℕ) (l : Loc) (h : p.draw.field 4 i l) :
    Space.read t l :=
  .inl (.inr (.inr (.inr (.inl ⟨i,h⟩))))

/-- The initial syndrome is the canonical representative of
the difference of the two residues. -/
theorem gap_val {x b : ℕ} (hx : x < Entry.modulus) (hb : b < Entry.modulus) :
    Entry.gap x b = ((x : ZMod 2013265921) - (b : ZMod 2013265921)).val := by
  have lt := Entry.gap_lt hx hb
  have sum := Entry.gap_add hx hb
  unfold Entry.modulus at lt sum
  have cast : ((Entry.gap x b : ℕ) : ZMod 2013265921) =
      (x : ZMod 2013265921) - (b : ZMod 2013265921) := by
    rw [eq_sub_iff_add_eq,← Nat.cast_add,← ZMod.natCast_mod (Entry.gap x b+b),sum]
  rw [← cast,ZMod.val_natCast,Nat.mod_eq_of_lt lt]

theorem valid (j : Job p k) (cfg : Config p) (h : Setup p f a)
    (tgt : a.target k < Entry.modulus) (ok : a.status = 0)
    (tail : Octet.Complete j.goal (machine p).init
      (fun t s => Abs s 166 (Context.loop t
        (LoopState.early p 0 ((a.target k : ZMod 2013265921) - a.ap k)) 0))) :
    Octet.Complete j.goal (machine p).init (fun t s => s = ((machine p).env t).start) := by
  refine tail.plain fun t s ht hs => ?_
  subst hs
  have act := j.act ht
  have res : a.ap (coeff t) < Entry.modulus := h.residues ok _ act
  have tgt : a.target (coeff t) < Entry.modulus := ht ▸ tgt
  obtain ⟨z,run,hz⟩ := Entry.arrive (R := Space.read t) (N := (machine p).init) h.input
    (params t) act tgt ok (target t _) (draw t _) (draw t _)
  obtain ⟨y,next,hy⟩ := Entry.beginColumn (R := Space.read t)
    (M := (machine p).init) (N := (machine p).init)
    cfg h.input.bounded tgt res (gap_val tgt res).symm hz
  exact ⟨y,run.before next,ht ▸ hy⟩

/-- A coefficient with a target word out of range leaves for the status
block with the code 1. -/
theorem invalid (j : Job p k) (h : Setup p f a) (tgt : ¬a.target k < Entry.modulus)
    (tail : Octet.Complete j.goal (machine p).init
      (fun t s => Abs s 30 (Context.complete t 1 1))) :
    Octet.Complete j.goal (machine p).init (fun t s => s = ((machine p).env t).start) := by
  refine tail.plain fun t s ht hs => ?_
  subst hs
  have tgt : ¬a.target (coeff t) < Entry.modulus := ht ▸ tgt
  obtain ⟨z,run,hz⟩ := Entry.invalid (R := Space.read t) (N := (machine p).init) h.input
    (params t) (j.act ht) tgt (target t _)
  refine ⟨z,run,hz.sub (Live.sub ?_)⟩
  unfold Entry.probed
  rw [ite_eq_right tgt]
  live

/-- A coefficient whose proposal failed leaves for the status block with
the code 0. -/
theorem failed (j : Job p k) (h : Setup p f a) (tgt : a.target k < Entry.modulus)
    (bad : a.status ≠ 0)
    (tail : Octet.Complete j.goal (machine p).init
      (fun t s => Abs s 30 (Context.complete t 0 1))) :
    Octet.Complete j.goal (machine p).init (fun t s => s = ((machine p).env t).start) := by
  refine tail.plain fun t s ht hs => ?_
  subst hs
  have tgt : a.target (coeff t) < Entry.modulus := ht ▸ tgt
  obtain ⟨z,run,hz⟩ := Entry.failed (R := Space.read t) (N := (machine p).init) h.input
    (params t) (j.act ht) tgt bad (target t _) (draw t _)
  refine ⟨z,run,hz.sub (Live.sub ?_)⟩
  unfold Entry.checked Entry.probed
  rw [ite_eq_left tgt]
  live

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Job
