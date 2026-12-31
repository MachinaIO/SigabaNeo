import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteLift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ImageProduct
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Convolution

/-!
# The cached public product of the lifted draw

The same in-place forward transform supplies both the public product
and the two-limb image. The inverse public transform writes to the
proposal buffer before the image product reuses the workspace.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ImageProduct
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
noncomputable section

variable {v : Buffer} {M : Mem} {p : Generated.Coordinates 31} {pub : Public 31}

/-- One limb in the contiguous order of the public and secret products. -/
def Rows {q : ℕ} [Fact q.Prime] (v : Buffer) (M : Mem) (tab : Table q)
    (f : Fin 136 ⊕ Fin 31 → Negacyclic (ZMod q) 1024) : Prop :=
  ∀ (j : Fin (136+31)) (k : Fin 1024), v.initialized M 4 (j.val*1024+k.val)
    (tab.transform (f (finSumFinEquiv.symm j)) k).val

section
variable {q : ℕ} [Fact q.Prime] {tab : Table q}
    {x : Fin 136 ⊕ Fin 31 → Negacyclic (ZMod q) 1024}
    {dst : Buffer} {N : Mem}

theorem Rows.top (h : Rows v M tab x)
    (link : v.Feeds M dst N 4 (136*1024) 0 0) (j : Fin 136) (k : Fin 1024) :
    dst.initialized N 4 (j.val*1024+k.val) (tab.transform (x (.inl j)) k).val := by
  have w := h (finSumFinEquiv (.inl j)) k
  rw [Equiv.symm_apply_apply] at w
  exact link.atZero (by omega) w

theorem Rows.bottom (h : Rows v M tab x)
    (link : v.Feeds M dst N 4 (31*1024) (136*1024) 0) (j : Fin 31) (k : Fin 1024) :
    dst.initialized N 4 (j.val*1024+k.val) (tab.transform (x (.inr j)) k).val := by
  have w := h (finSumFinEquiv (.inr j)) k
  rw [Equiv.symm_apply_apply] at w
  change v.initialized M 4 ((136+j.val)*1024+k.val) _ at w
  rw [Nat.add_mul, Nat.add_assoc] at w
  exact link.tail (by omega) w

/-- The left rows and the rows produced by subtraction form the public operand. -/
theorem Rows.join
    (left : ∀ (i : Fin 136) (k : Fin 1024), v.initialized M 4 (i.val*1024+k.val)
      (tab.transform (x (.inl i)) k).val)
    (right : ∀ (j : Fin 31) (k : Fin 1024), v.initialized M 4 (136*1024+(j.val*1024+k.val))
      (tab.transform (x (.inr j)) k).val) : Rows v M tab x := by
  intro i k
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl j => exact left j k
  | inr j =>
    change v.initialized M 4 ((136+j.val)*1024+k.val) _
    rw [Nat.add_mul, Nat.add_assoc]
    exact right j k

theorem Rows.transfer (h : Rows v M tab x) (link : v.Feeds M dst N 4 (167*1024) 0 0) :
    Rows dst N tab x :=
  fun i k => link.atZero (by omega) (h i k)

end

private theorem read_stored {q n : ℕ} {ι : Type} [Fintype ι]
    (x : ZV (flatRows ι n)) (j : ι) (k : Fin n) :
    ((readMod (ι := ι) (N := n) q x j).coeffs k).val =
      (x (Fintype.equivFin _ (j,k)) : ZMod q).val := rfl

theorem forward (h : White.Lifted v M p) (n : Ntt.Pair (136+31)) (ok : n.Ready true)
    (lo : v.Feeds M n.lo.src (n.start true) 4 (167*1024) 0 0)
    (hi : v.Feeds M n.hi.src (n.start true) 4 (167*1024) 349184 0) :
    ∃ s, Result (Ntt.machine (136+31) 2 n.packed n.heap true) s ∧
      Rows n.lo.dst s.mem mainTable (stored 2013265921 p) ∧
      Rows n.hi.dst s.mem auxTable (stored 1811939329 p) := by
  have index (j : Fin (136+31)) (k : Fin 1024) :
      (Finish.offset (finSumFinEquiv.symm j) k).val = j.val*1024+k.val := by
    rw [Finish.offset,finProdFinEquiv_apply_val,Equiv.apply_symm_apply]
    change k.val+1024*j.val = _
    omega
  refine Ntt.Pair.forward ok (fun j => stored 2013265921 p (finSumFinEquiv.symm j))
    (fun j => stored 1811939329 p (finSumFinEquiv.symm j)) ?_ ?_
  · intro j k
    have a := (h (finSumFinEquiv.symm j) k).1
    rw [index] at a
    have bound : j.val*1024+k.val < 167*1024 := by omega
    have r := lo.atZero bound a
    unfold stored
    rw [read_stored]
    exact r
  · intro j k
    have a := (h (finSumFinEquiv.symm j) k).2
    rw [index,Nat.add_comm _ 349184] at a
    have bound : j.val*1024+k.val < 167*1024 := by omega
    have r := hi.tail bound a
    unfold stored
    rw [read_stored]
    exact r

/-- The words stored in the public-product field of an accepted proposal. -/
def Cached (v : Buffer) (M : Mem) (pub : Public 31) (p : Generated.Coordinates 31) : Prop :=
  ∀ k : Fin 1024, v.initialized M 4 k.val ((ap 2 pub p).coeffs k).val

theorem cache (h : Rows v M mainTable (stored 2013265921 p))
    (b : Product.Vector 1 (136+31)) (ready : b.Ready) (op : b.op = .direct)
    (key : Rows (b.left.buf 0) b.job.prog.init mainTable pub)
    (same : v.Feeds M (b.right.buf 0) b.job.prog.init 4 (167*1024) 0 0) :
    Maximum.Executes b.job.prog b.job.visible (fun s =>
      b.Restore (fun dst mem => Cached dst mem pub p) s.mem) := by
  let a := fun _ : Fin 1 => fun j : Fin (136+31) => pub (finSumFinEquiv.symm j)
  let x := fun j : Fin (136+31) => stored 2013265921 p (finSumFinEquiv.symm j)
  refine (Product.Vector.convolve ready a x ?_ ?_).map ?_
  · intro i j k
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [op, Product.index_direct]
    simpa only [Fin.val_zero, Nat.zero_mul, Nat.zero_add] using key j k
  · intro j k
    exact same.atZero (by omega) (h j k)
  · intro s run
    refine run.map (fun dst m out k => ?_)
    have prod : mainTable.combine (a 0) x 0 = ap 2 pub p := by
      rw [ap,ite_eq_left (show Lifting.components 2 = 1 by decide)]
      unfold Table.combine
      apply congrArg mainTable.restore
      funext j
      rw [mainTable.transform_at 0,map_zero]
      rfl
    have result := out 0 k
    rw [prod] at result
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using result

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ImageProduct
