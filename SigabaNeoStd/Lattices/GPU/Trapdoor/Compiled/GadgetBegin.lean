import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetJob

/-!
# The first loads of a coefficient of `gadget_kernel`

Every lane of an active coefficient starts at the entry of the kernel and
reads its target word. Three cases follow.

* `valid`: the target word is below the modulus and the proposal succeeded.
  The lane reaches the first ballot of the lift at instruction 225.
* `invalid`: the target word is out of range. The lane leaves for the status
  block with the code 1.
* `failed`: the proposal reported a failure. The lane leaves for the status
  block with the code 0.

Each theorem reduces the run of the kernel from its initial state to the
run from the state that these loads reach. No lane writes memory.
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

/-- The word that instruction 36 leaves is the canonical representative of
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

/-- A coefficient with a target word below the modulus and a successful
proposal starts the first ballot of its lift. -/
theorem valid (j : Job p k) (h : Setup p f a) (tgt : a.target k < Entry.modulus)
    (ok : a.status = 0)
    (tail : Octet.Complete j.goal (machine p).init
      ((Sampling.Draw.lift ((a.target k : ZMod 2013265921) - a.ap k)).Start 0)) :
    Octet.Complete j.goal (machine p).init (fun t s => s = ((machine p).env t).start) := by
  refine tail.plain fun t s ht hs => ?_
  subst hs
  have act := j.act ht
  have res : a.ap (coeff t) < Entry.modulus := h.residues ok _ act
  have tgt : a.target (coeff t) < Entry.modulus := ht ▸ tgt
  obtain ⟨z,run,hz,-⟩ := Lift.enter (R := Space.read t) (N := (machine p).init) h.input
    (params t) act tgt res ok (target t _) (draw t _) (draw t _)
  refine ⟨z,run,?_⟩
  subst ht
  have live := Context.lift_start (t := t) (gap_val tgt res)
  have next : Abs z 225 (Context.lift t ((a.target (coeff t) : ZMod 2013265921) -
      a.ap (coeff t)) 0) := hz.sub live.sub
  simpa only [Sampling.Draw.Start,Tail.liftNext,
    ite_eq_left (show 0 < Read.attempts by decide)] using next

/-- A coefficient with a target word out of range leaves for the status
block with the code 1. -/
theorem invalid (j : Job p k) (h : Setup p f a) (tgt : ¬a.target k < Entry.modulus)
    (tail : Octet.Complete j.goal (machine p).init
      (fun t s => Abs s 5019 (Context.complete t 1 1))) :
    Octet.Complete j.goal (machine p).init (fun t s => s = ((machine p).env t).start) := by
  refine tail.plain fun t s ht hs => ?_
  subst hs
  have tgt : ¬a.target (coeff t) < Entry.modulus := ht ▸ tgt
  obtain ⟨z,run,hz⟩ := Entry.invalid (R := Space.read t) (N := (machine p).init) h.input
    (params t) (j.act ht) tgt (target t _)
  refine ⟨z,run,hz.sub (Live.sub ?_)⟩
  unfold Entry.probed
  rw [ite_eq_right tgt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

/-- A coefficient whose proposal failed leaves for the status block with
the code 0. -/
theorem failed (j : Job p k) (h : Setup p f a) (tgt : a.target k < Entry.modulus)
    (bad : a.status ≠ 0)
    (tail : Octet.Complete j.goal (machine p).init
      (fun t s => Abs s 5019 (Context.complete t 0 1))) :
    Octet.Complete j.goal (machine p).init (fun t s => s = ((machine p).env t).start) := by
  refine tail.plain fun t s ht hs => ?_
  subst hs
  have tgt : a.target (coeff t) < Entry.modulus := ht ▸ tgt
  obtain ⟨z,run,hz⟩ := Entry.failed (R := Space.read t) (N := (machine p).init) h.input
    (params t) (j.act ht) tgt bad (target t _) (draw t _)
  refine ⟨z,run,hz.sub (Live.sub ?_)⟩
  unfold Entry.checked Entry.probed
  rw [ite_eq_left tgt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Job
