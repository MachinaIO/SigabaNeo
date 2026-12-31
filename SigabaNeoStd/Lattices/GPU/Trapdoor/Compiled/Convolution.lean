import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttRows
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixVector
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff

/-!
# Connecting the product and inverse transform

For one-column launches the same two grids compute the cached public
product and the correction. The source of the inverse transform sees
the actual destination bytes of the matrix launch. Its destination may
alias its source.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {m n : ℕ} {b : Vector m n}

/-- A continuation on the restored rows. Inputs are only the launch
layout, tables and continuity of the preceding product buffer. -/
def Vector.Restore (b : Vector m n) (post : Buffer → Mem → Prop) (M : Mem) : Prop :=
  ∀ inv : Ntt.Batch m, inv.Ready false mainTable →
    (b.dst.buf 0).Feeds M inv.ports.src (inv.start false) 4 (m*1024) 0 0 →
    ∃ s, Result (Ntt.machine m 1 inv.packed inv.heap false) s ∧ post inv.ports.dst s.mem

theorem Vector.convolve (ready : b.Ready)
    (a : Fin m → Fin n → Negacyclic (ZMod 2013265921) 1024)
    (v : Fin n → Negacyclic (ZMod 2013265921) 1024)
    (ha : ∀ (i : Fin m) (j : Fin n) (k : Fin 1024), (b.left.buf 0).initialized b.job.prog.init 4
      (Product.index m n b.op i.val j.val k.val) (mainTable.transform (a i j) k).val)
    (hv : ∀ (j : Fin n) (k : Fin 1024), (b.right.buf 0).initialized b.job.prog.init 4 (j.val*1024+k.val)
      (mainTable.transform (v j) k).val) :
    Maximum.Executes b.job.prog b.job.visible (fun s => b.Restore (fun dst M =>
      ∀ (i : Fin m) (k : Fin 1024), dst.initialized M 4 (i.val*1024+k.val)
        ((mainTable.combine (a i) v 0).coeffs k).val) s.mem) := by
  let x := fun i j => mainTable.transform (a i j)
  let y := fun j => mainTable.transform (v j)
  refine (b.execute ready x y ha hv).map ?_
  intro s product inv ok next
  let z := fun i k => Table.inner (fun j => x i j k) (fun j => y j k) 0
  obtain ⟨r,done,out,-⟩ := Ntt.Batch.inverse ok z (fun i k =>
    next.atZero (by have := i.isLt; have := k.isLt; omega) (product i k))
  refine ⟨r,done,fun i k => ?_⟩
  have eq : mainTable.combine (a i) v 0 = mainTable.restore (z i) := by
    unfold Table.combine
    apply congrArg mainTable.restore
    funext j
    rw [mainTable.transform_at 0,map_zero]
  rw [eq]
  exact out i k

/-- Use a stronger postcondition for the same two launches. -/
theorem Vector.Restore.map {M : Mem} {P Q : Buffer → Mem → Prop}
    (h : b.Restore P M) (step : ∀ dst m, P dst m → Q dst m) : b.Restore Q M := by
  intro inv ok link
  obtain ⟨s,run,out⟩ := h inv ok link
  exact ⟨s,run,step _ _ out⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
