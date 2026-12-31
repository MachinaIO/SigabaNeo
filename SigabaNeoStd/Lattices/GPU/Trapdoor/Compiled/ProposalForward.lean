import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixWords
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
