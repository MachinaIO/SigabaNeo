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

/-- The conjugated left operand over the single limb of the launch. -/
private def lhs (t : Secret 31) :
    ∀ z : Fin 1, Fin 31 → Fin 136 → Fin 1024 → ZMod (Product.prime z.val) :=
  Fin.cases (fun j i k => secretSlot t mainTable j i k.rev) fun i => i.elim0

/-- The transposed right operand over the single limb of the launch. -/
private def rhs (t : Secret 31) :
    ∀ z : Fin 1, Fin 136 → Fin 31 → Fin 1024 → ZMod (Product.prime z.val) :=
  Fin.cases (fun i j k => secretSlot t mainTable j i k) fun i => i.elim0

private theorem lhs_zero (t : Secret 31) (j : Fin 31) (i : Fin 136) (k : Fin 1024) :
    lhs t 0 j i k = secretSlot t mainTable j i k.rev := rfl

private theorem rhs_zero (t : Secret 31) (i : Fin 136) (j : Fin 31) (k : Fin 1024) :
    rhs t 0 i j k = secretSlot t mainTable j i k := rfl

/-- The product words in the order of the destination of the matrix grid. -/
private def cells (t : Secret 31) : Values := fun i =>
  if h : i < 31*31*1024 then
    Table.inner
      (fun c ↦ secretSlot t mainTable ⟨i/1024/31,by omega⟩ c
        (Fin.rev ⟨i%1024,Nat.mod_lt _ (by decide)⟩))
      (fun c ↦ secretSlot t mainTable ⟨i/1024%31,Nat.mod_lt _ (by decide)⟩ c
        ⟨i%1024,Nat.mod_lt _ (by decide)⟩) 0
  else 0

private theorem cells_position (t : Secret 31) (j k : Fin 31) (s : Fin 1024) :
    cells t (position j k s) =
      Table.inner (fun i ↦ secretSlot t mainTable j i s.rev)
        (fun i ↦ secretSlot t mainTable k i s) 0 := by
  have hj := j.isLt
  have hk := k.isLt
  have hs := s.isLt
  have e : cells t (position j k s) = _ := dite_eq_left (by unfold position; omega)
  rw [e]
  have ej : (⟨position j k s/1024/31,by unfold position; omega⟩ : Fin 31) = j :=
    Fin.ext (by unfold position; simp; omega)
  have ek : (⟨position j k s/1024%31,Nat.mod_lt _ (by decide)⟩ : Fin 31) = k :=
    Fin.ext (by unfold position; simp; omega)
  have es : (⟨position j k s%1024,Nat.mod_lt _ (by decide)⟩ : Fin 1024) = s :=
    Fin.ext (by unfold position; simp)
  rw [ej,ek,es]

/-- The matrix grid on the transformed secret and then the diagonal update store the
primary limb of the Gram table. -/
theorem gramProduct (b : Product.Batch 31 136 31 1) (h : b.Ready)
    (op : b.op = .conjugate) (opR : b.opR = .transpose) (acc : b.acc = false)
    {t : Secret 31} {src : Buffer} {M : Mem}
    (hT : SecretWords src M mainTable t)
    (feedL : src.Feeds M (b.left.buf 0) b.job.prog.init 4 (31*136*1024) 0 0)
    (feedR : src.Feeds M (b.right.buf 0) b.job.prog.init 4 (31*136*1024) 0 0) :
    Maximum.Executes b.job.prog b.job.visible (fun z =>
      ∀ (gram : Buffer) (heap : List Alloc),
      (launch gram heap).Admits identity_kernel →
      gram.Fits heap (4*31*31*1024) →
      (b.dst.buf 0).Feeds z.mem gram ((launch gram heap).init identity_kernel)
        4 (31*31*1024) 0 0 →
      ∃ d, decodeEntry identityArt = some d ∧ ∃ s,
        Result ((launch gram heap).prog d) s ∧ ∀ j k : Fin 31, ∀ c : Fin 1024,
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
  have all : ∀ i < 31*31*1024, gram.initialized ((launch gram heap).init identity_kernel)
      4 i (cells t i).val := fun i hi => by
    have e : cells t i = _ := dite_eq_left hi
    rw [e]
    have r := feeds.atZero (i := (i/1024/31*31+i/1024%31)*1024+i%1024) (by omega)
      (product 0 ⟨i/1024/31,by omega⟩ ⟨i/1024%31,Nat.mod_lt _ (by decide)⟩
        ⟨i%1024,Nat.mod_lt _ (by decide)⟩)
    rw [show (i/1024/31*31+i/1024%31)*1024+i%1024 = i by omega,acc] at r
    simp only [lhs_zero,rhs_zero] at r
    exact r
  have input : Input gram heap (cells t) :=
    { admit := admit
      size := size
      data := fun u => all _ (by
        have := index_bound (by decide) u
        have := row_bound (by decide) u
        unfold diag
        omega) }
  exact table rfl input (cells_position t) fun j k _ c => all _ (by
    have := j.isLt
    have := k.isLt
    have := c.isLt
    unfold position
    omega)

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Identity
