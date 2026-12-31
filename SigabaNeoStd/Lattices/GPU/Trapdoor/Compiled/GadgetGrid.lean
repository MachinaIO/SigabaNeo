import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetJob
import SigabaNeoStd.GPU.PTX.Block.MaximumGrid

/-!
# Parallel composition of the gadget grid

The launch of `gadget_kernel` has 128 blocks of 64 threads, which are the
eight lanes of each of the 1024 coefficients. The octets of distinct
coefficients advance independently. They write disjoint private frames
and rows. Their only common write is the atomic maximum on the status word
of the output.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (Params Id machine coeff lane)
open Octet (region)

variable {p : Params}

/-- Every thread of the exact launch serves one of the 1024 coefficients. -/
theorem coeff_lt (blocks : p.blocks = 128) (t : Id p) : coeff t < 1024 := by
  have := Entry.thread_lt t
  unfold coeff
  omega

/-- Every thread of the exact launch passes the guard of the kernel. -/
theorem active (blocks : p.blocks = 128) (t : Id p) : Entry.Active t :=
  coeff_lt blocks t

/-- The only bytes that the launch may overwrite are the memory owned by
its lanes and the status word of the output. -/
def writable (p : Params) (l : Loc) :=
  (∃ t : Id p, Space.own t l) ∨ (Status.status p).owns l

/-- All interleavings from the actual launch state. -/
theorem grid (blocks : p.blocks = 128) (sep : Space.Separate p)
    (hz : (Status.status p).Has (machine p).init 0) (cap : ℕ) (result : Id p → ℕ)
    (exactMax : ∃ t, result t = cap) (image : Mem)
    (each : ∀ k : Fin 1024, ∃ (U : WriteSet) (N : Mem),
      (∀ l, U l → region (p := p) k.val Space.own l) ∧
      (∀ l, region (p := p) k.val Space.published l → U l ∧ N l = image l) ∧
      Maximum.Run (machine p) (Broadcast.group k.val) 1 (Status.status p) cap result
        (region (p := p) k.val Space.read) U (PtxSym.Block.initial (machine p)) N) :
    ∃ W : WriteSet, (∀ l, W l → writable p l) ∧ Maximum.Executes (machine p) W (fun z =>
      (Status.status p).Has z.mem cap ∧
        ∀ (t : Id p) l, Space.published t l → z.mem l = image l) := by
  let I := Fin 1024
  have act := active blocks
  choose W N owned out run using each
  let R (l : Loc) := ∃ i : I, region (p := p) i.val Space.read l
  let U (l : Loc) := ∃ i : I, W i l
  have conflict (i j : I) (l : Loc) (a : W i l)
      (b : region (p := p) j.val Space.read l ∨ W j l) : i = j := by
    obtain ⟨t,ht,o⟩ := owned i l a
    have other : ∃ u : Id p, coeff u = j.val ∧ (Space.read u l ∨ Space.own u l) := by
      rcases b with ⟨u,hu,r⟩ | b
      · exact ⟨u,hu,.inl r⟩
      · obtain ⟨u,hu,r⟩ := owned j l b
        exact ⟨u,hu,.inr r⟩
    obtain ⟨u,hu,r⟩ := other
    have e := sep.free (act t) (act u) l o r
    exact Fin.ext (ht.symm.trans ((congrArg coeff e).trans hu))
  have own : Owners (fun _ : I => True) U W :=
    ⟨fun l => by simp only [U,true_and],
      fun i j _ _ l a b => conflict i j l a (.inr b)⟩
  obtain ⟨M,_,memory⟩ := own.combine (machine p).init N
  have parts : Partition (fun _ => True) R U
      (fun i : I => Broadcast.group (p := p) i.val)
      (fun i => region (p := p) i.val Space.read) W := by
    refine ⟨fun t => ⟨fun _ => ⟨⟨_,coeff_lt blocks t⟩,rfl⟩,fun _ => trivial⟩,
      fun _ _ _ a b => Fin.ext (a.symm.trans b),fun i _ e => ⟨i,e⟩,
      fun _ => Iff.rfl,conflict⟩
  have full : Maximum.Run (machine p) (fun _ => True) 2 (Status.status p) cap result
      R U (PtxSym.Block.initial (machine p)) M := by
    refine Maximum.Run.promote (r := 1) (Maximum.Run.parallel parts ?_ ?_) (by decide)
    · rintro l flag (⟨i,t,_,r⟩|⟨i,a⟩)
      · exact sep.apart (act t) l flag r
      · obtain ⟨t,_,o⟩ := owned i l a
        exact sep.sep (act t) l o flag
    · exact fun i => (run i).change (Agreement.refl _) (memory i trivial)
  refine ⟨fun l => U l ∨ (Status.status p).owns l,?_,(full.finish hz exactMax).map ?_⟩
  · rintro l (⟨i,w⟩|flag)
    · obtain ⟨t,_,o⟩ := owned i l w
      exact .inl ⟨t,o⟩
    · exact .inr flag
  rintro z ⟨flag,stores⟩
  refine ⟨flag,fun t l pub => ?_⟩
  let i : I := ⟨coeff t,coeff_lt blocks t⟩
  obtain ⟨w,e⟩ := out i l ⟨t,rfl,pub⟩
  exact (stores l ⟨i,w⟩).trans ((memory i trivial l w).symm.trans e)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
