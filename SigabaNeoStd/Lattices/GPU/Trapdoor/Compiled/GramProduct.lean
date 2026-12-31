import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixBatch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Gram

/-!
# The Gram table from the raw product and the diagonal update

The raw matrix product of the conjugated view of the transformed secret with its
transposed view, followed by the diagonal update on the product words, stores the
primary limb of the Gram table. Both launches are the actual PTX kernels. The words
of the product are derived from the postcondition of the matrix grid, so the only
assumptions on the second launch concern the placement of its buffer.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Identity
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {w : ℕ}

/-- The conjugated left operand over the single limb of the launch. -/
private def lhs (t : Secret w) :
    ∀ z : Fin 1, Fin w → Fin 136 → Fin 1024 → ZMod (Product.prime z.val) :=
  Fin.cases (fun j i k => secretSlot t mainTable j i k.rev) fun i => i.elim0

/-- The transposed right operand over the single limb of the launch. -/
private def rhs (t : Secret w) :
    ∀ z : Fin 1, Fin 136 → Fin w → Fin 1024 → ZMod (Product.prime z.val) :=
  Fin.cases (fun i j k => secretSlot t mainTable j i k) fun i => i.elim0

private theorem lhs_zero (t : Secret w) (j : Fin w) (i : Fin 136) (k : Fin 1024) :
    lhs t 0 j i k = secretSlot t mainTable j i k.rev := rfl

private theorem rhs_zero (t : Secret w) (i : Fin 136) (j : Fin w) (k : Fin 1024) :
    rhs t 0 i j k = secretSlot t mainTable j i k := rfl

/-- The product words in the order of the destination of the matrix grid. -/
private def cells (t : Secret w) : Values :=
  flat fun j k s => Table.inner (fun i ↦ secretSlot t mainTable j i s.rev)
    (fun i ↦ secretSlot t mainTable k i s) 0

private theorem cells_position (t : Secret w) : products t (cells t) :=
  fun j k s => flat_position _ j k s

/-- The matrix grid on the transformed secret and then the diagonal update store the
primary limb of the Gram table. -/
theorem gramProduct (hw : w ≤ 60) (b : Product.Batch w 136 w 1) (h : b.Ready)
    (op : b.op = .conjugate) (opR : b.opR = .transpose) (acc : b.acc = false)
    {t : Secret w} {src : Buffer} {M : Mem}
    (hT : SecretWords src M mainTable t)
    (feedL : src.Feeds M (b.left.buf 0) b.job.prog.init 4 (w*136*1024) 0 0)
    (feedR : src.Feeds M (b.right.buf 0) b.job.prog.init 4 (w*136*1024) 0 0) :
    Maximum.Executes b.job.prog b.job.visible (fun z =>
      ∀ (gram : Buffer) (heap : List Alloc),
      (launch w gram heap).Admits (kernel w) →
      gram.Fits heap (4*(w*w*1024)) →
      (b.dst.buf 0).Feeds z.mem gram ((launch w gram heap).init (kernel w))
        4 (w*w*1024) 0 0 →
      ∃ s,
        Result ((launch w gram heap).prog (kernel w)) s ∧ ∀ j k : Fin w, ∀ c : Fin 1024,
          gram.initialized s.mem 4 (position j k c) (gramSlot t j k c).val) := by
  refine (b.execute h (lhs t) (rhs t) (fun _ _ _ _ => 0) ?_ ?_ ?_).map ?_
  · intro z j i k
    obtain rfl := Fin.fin_one_eq_zero z
    have hj := j.isLt
    have hi := i.isLt
    have hk := k.isLt
    rw [op,Product.index_conjugate]
    have r := feedL.atZero (i := (j.val*136+i.val)*1024+(1023-k.val)) (by omega)
      (by have q := hT j i k.rev; rwa [Fin.val_rev,show 1024-(k.val+1) = 1023-k.val by omega] at q)
    exact r
  · intro z i j k
    obtain rfl := Fin.fin_one_eq_zero z
    have hj := j.isLt
    have hi := i.isLt
    have hk := k.isLt
    rw [opR,Product.index_transpose]
    exact feedR.atZero (by omega) (hT j i k)
  · intro on
    rw [acc] at on
    cases on
  intro z product gram heap admit size feeds
  have all : ∀ i < w*w*1024, gram.initialized ((launch w gram heap).init (kernel w))
      4 i (cells t i).val := fun i hi => by
    obtain ⟨j,k,c,rfl⟩ := all_positions i hi
    have e := product 0 j k c
    rw [acc] at e
    simp only [lhs_zero,rhs_zero] at e
    rw [cells_position t j k c]
    apply feeds.atZero hi
    rw [position,Nat.add_comm,Nat.mul_comm 1024]
    exact e
  have input : Input w gram heap (cells t) :=
    ⟨hw,admit,size,fun u => all _ (diag_lt u)⟩
  exact table input (cells_position t) fun j k _ c => all _ (position_lt j k c)

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Identity
