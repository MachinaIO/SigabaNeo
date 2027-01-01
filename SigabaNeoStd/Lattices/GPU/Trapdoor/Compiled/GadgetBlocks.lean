import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDistanceWords

/-!
# Reading basic blocks directly from the decoded gadget kernel

The straight segments use natural-number registers, including widened
temporaries. The trace records the registers preserved across each branch.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Distance.Trace
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open LiftFix (word Holds targets Yields)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {C : List PInstr} {ρ σ : LiftFix.Words}
variable {W : ℕ → Bool}

/-- Slice a specialized instruction stream and execute the straight-line part. -/
theorem segment (r : Trace P t R M N W s pc ρ) (hc : (P.env t).code = C) (n : ℕ)
    (wr : (targets ((C.drop pc).take n)).all W = true)
    (y : Yields ((C.drop pc).take n) ρ σ)
    (len : ((C.drop pc).take n).length = n := by rfl) :
    Trace P t R M N W s (pc+n) σ := by
  refine r.run hc _ ?_ len wr y
  intro j hj
  have l : j < n := lt_of_lt_of_eq hj len
  rw [← List.getElem?_eq_getElem hj,List.getElem?_take,ite_eq_left l,List.getElem?_drop]

/-- Use the template for slices that have no profile-dependent immediates.
The equality is checked against the actual instruction stream at each use. -/
def block (pc n : ℕ) : List PInstr := (gadget_kernel.body.drop pc).take n

theorem more (r : Trace P t R M N W s pc ρ) (hc : (P.env t).code = C)
    (n : ℕ) (wr : (targets (block pc n)).all W = true)
    (y : Yields (block pc n) ρ σ) (len : (block pc n).length = n := by rfl)
    (eq : (C.drop pc).take n = block pc n := by rfl) :
    Trace P t R M N W s (pc+n) σ :=
  r.segment hc n (eq.symm ▸ wr) (eq.symm ▸ y) (eq.symm ▸ len)

theorem fall (r : Trace P t R M N W s pc ρ) (hc : (P.env t).code = C) {dest p : ℕ}
    (hi : C[pc]? = some (some (p,true),.bra dest)) (hp : word ρ p = some 0) :
    Trace P t R M N W s (pc+1) ρ := by
  obtain ⟨a,l,ha,keep⟩ := r
  have he : (P.env t).code[a.pc]? = some (some (p,true),.bra dest) := by rw [hc,ha.pc]; exact hi
  have step := ptx_step_bra_fall ha.fault he (by simp [Guard.eval,TState.val,ha.regs _ _ hp])
  exact ⟨_,l.before (Lane.pure (fun sc => by cases sc <;> simp [reached,he]) step),
    ⟨ha.fault,congrArg (·+1) ha.pc,ha.regs⟩,keep⟩

theorem jump (r : Trace P t R M N W s pc ρ) (hc : (P.env t).code = C) {dest p : ℕ}
    (hi : C[pc]? = some (some (p,true),.bra dest)) (hp : word ρ p = some 1) :
    Trace P t R M N W s dest ρ := by
  obtain ⟨a,l,ha,keep⟩ := r
  have he : (P.env t).code[a.pc]? = some (some (p,true),.bra dest) := by rw [hc,ha.pc]; exact hi
  have step := ptx_step_bra_taken ha.fault he (by simp [Guard.eval,TState.val,ha.regs _ _ hp])
  exact ⟨_,l.before (Lane.pure (fun sc => by cases sc <;> simp [reached,he]) step),
    ⟨ha.fault,rfl,ha.regs⟩,keep⟩

theorem keep (r : Trace P t R M N W s pc ρ) (cov : LiftFix.Covers ρ σ) :
    Trace P t R M N W s pc σ := by
  obtain ⟨a,l,h,f⟩ := r
  exact ⟨a,l,⟨h.fault,h.pc,fun i v e => h.regs i v (cov.sub i v e)⟩,f⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Distance.Trace
