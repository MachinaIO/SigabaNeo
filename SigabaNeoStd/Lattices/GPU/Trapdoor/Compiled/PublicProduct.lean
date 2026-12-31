import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixVector
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Key

/-!
# The right block of a generated public key

The direct matrix by vector product of the transformed secret and the left block,
followed by the subtract grid on the same destination, stores the transformed right
polynomials of a generated key. Both launches are the actual PTX kernels. The values
of the product are derived from the postcondition of the matrix grid.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Gates SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {w radix : ℕ}

/-- The buffer holds the transformed right polynomials of the public row. -/
def Right (pub : Public w) (v : Buffer) (M : Mem) : Prop :=
  ∀ (j : Fin w) (k : Fin 1024),
    v.initialized M 4 (j.val*1024+k.val) (mainTable.transform (pub (.inr j)) k).val

/-- The product words in the order of the subtract grid. -/
private def cells (pub : Public w) (t : Secret w) : Values := fun i =>
  if h : i < w*1024 then
    Table.inner
      (fun c ↦ secretSlot t mainTable ⟨i/1024,by omega⟩ c ⟨i%1024,Nat.mod_lt _ (by decide)⟩)
      (fun c ↦ mainTable.transform (pub (.inl c)) ⟨i%1024,Nat.mod_lt _ (by decide)⟩) 0
  else 0

/-- The matrix grid and then the subtract grid store the right block of a generated key. -/
theorem generated (b : Product.Vector w 136) (h : b.Ready) (op : b.op = .direct)
    {pub : Public w} {t : Secret w} (gen : Generated radix pub t)
    (hT : SecretWords (b.left.buf 0) b.job.prog.init Transform.mainTable t)
    (hA : ∀ (i : Fin 136) (k : Fin 1024),
      (b.right.buf 0).initialized b.job.prog.init 4 (i.val*1024+k.val)
        (Transform.mainTable.transform (pub (.inl i)) k).val) :
    Maximum.Executes b.job.prog b.job.visible (fun z => ∀ heap : List Alloc,
      (launch w (b.dst.buf 0) heap).Admits (kernel radix) →
      (b.dst.buf 0).Fits heap (4*w*1024) →
      (b.dst.buf 0).Feeds z.mem (b.dst.buf 0)
        ((launch w (b.dst.buf 0) heap).init (kernel radix)) 4 (w*1024) 0 0 →
      ∃ s, Result ((launch w (b.dst.buf 0) heap).prog (kernel radix)) s ∧
        Right pub (b.dst.buf 0) s.mem) := by
  refine (b.execute h (fun j i k => secretSlot t mainTable j i k)
    (fun i k => mainTable.transform (pub (.inl i)) k) (fun j i k => ?_) hA).map ?_
  · rw [op,Product.index_direct]
    exact hT j i k
  intro z product heap admit size feeds
  have input : Input radix w (b.dst.buf 0) heap (cells pub t) :=
    { width := gen.digits
      admit := admit
      size := size
      data := fun i hi => by
        have e : cells pub t i = _ := dite_eq_left hi
        rw [e]
        have r := feeds.atZero (i := i/1024*1024+i%1024) (by omega)
          (product ⟨i/1024,by omega⟩ ⟨i%1024,Nat.mod_lt _ (by decide)⟩)
        rwa [show i/1024*1024+i%1024 = i by omega] at r }
  have prod : products (pub ∘ Sum.inl) t (cells pub t) := fun j k => by
    have hj := j.isLt
    have hk := k.isLt
    have e : cells pub t (k.val+1024*j.val) = _ := dite_eq_left (by omega)
    rw [e]
    have ej : (⟨(k.val+1024*j.val)/1024,by omega⟩ : Fin w) = j := Fin.ext (by simp; omega)
    have ek : (⟨(k.val+1024*j.val)%1024,Nat.mod_lt _ (by decide)⟩ : Fin 1024) = k :=
      Fin.ext (by simp)
    rw [ej,ek]
    rfl
  obtain ⟨s,ho⟩ := execute input
  refine ⟨s,ho.finished,fun j k => ?_⟩
  have hj := j.isLt
  have hk := k.isLt
  have he := product_value (b := radix) gen.digits prod j k
  rw [← row_generated gen] at he
  rw [← he,show j.val*1024+k.val = k.val+1024*j.val by omega]
  apply ho.read
  · exact (Table.sub _ _).val_lt.trans (by decide)
  obtain ⟨u,hu⟩ := covers (i := k.val + 1024*j.val) (x := 4*w) (by omega)
  refine ⟨u,?_⟩
  change ∀ l, (b.dst.buf 0).field 4 (k.val+1024*j.val) l → (b.dst.buf 0).field 4 (index u) l
  rw [hu]
  exact fun _ => id

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract
