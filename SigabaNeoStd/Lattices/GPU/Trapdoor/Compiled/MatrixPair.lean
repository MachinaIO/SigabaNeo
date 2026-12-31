import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixBatch

/-!
# Two-limb matrix products of the raw product launch

A launch of `raw_matrix_mul_kernel` with two limbs multiplies the operands of the main
prime in limb zero and the operands of the auxiliary prime in limb one. The statement
reads the actual words of each limb as field elements of its own prime and returns the
words of both results. The image product and the refinement product are instances.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Transform

namespace Batch

variable {m n c : ℕ}

/-- Cells of the main prime in limb zero and of the auxiliary prime in limb one. -/
private def both {r s : ℕ} (x₀ : Fin r → Fin s → Fin 1024 → ZMod 2013265921)
    (x₁ : Fin r → Fin s → Fin 1024 → ZMod 1811939329) :
    ∀ z : Fin 2, Fin r → Fin s → Fin 1024 → ZMod (prime z.val)
  | ⟨0,_⟩ => x₀
  | ⟨1,_⟩ => x₁

/-- The launch stores the product of the actual words of each limb plus the optional
addend of that limb. -/
theorem pair (b : Batch m n c 2) (h : b.Ready)
    (x₀ : Fin m → Fin n → Fin 1024 → ZMod 2013265921)
    (x₁ : Fin m → Fin n → Fin 1024 → ZMod 1811939329)
    (y₀ : Fin n → Fin c → Fin 1024 → ZMod 2013265921)
    (y₁ : Fin n → Fin c → Fin 1024 → ZMod 1811939329)
    (a₀ : Fin m → Fin c → Fin 1024 → ZMod 2013265921)
    (a₁ : Fin m → Fin c → Fin 1024 → ZMod 1811939329)
    (hx₀ : ∀ (i : Fin m) (u : Fin n) (k : Fin 1024),
      (b.left.buf 0).initialized b.job.prog.init 4 (Product.index m n b.op i.val u.val k.val)
        (x₀ i u k).val)
    (hx₁ : ∀ (i : Fin m) (u : Fin n) (k : Fin 1024),
      (b.left.buf 1).initialized b.job.prog.init 4 (Product.index m n b.op i.val u.val k.val)
        (x₁ i u k).val)
    (hy₀ : ∀ (u : Fin n) (j : Fin c) (k : Fin 1024),
      (b.right.buf 0).initialized b.job.prog.init 4 (Product.index n c b.opR u.val j.val k.val)
        (y₀ u j k).val)
    (hy₁ : ∀ (u : Fin n) (j : Fin c) (k : Fin 1024),
      (b.right.buf 1).initialized b.job.prog.init 4 (Product.index n c b.opR u.val j.val k.val)
        (y₁ u j k).val)
    (ha₀ : b.acc → ∀ (i : Fin m) (j : Fin c) (k : Fin 1024),
      (b.add.buf 0).initialized b.job.prog.init 4 ((i.val*c+j.val)*1024+k.val) (a₀ i j k).val)
    (ha₁ : b.acc → ∀ (i : Fin m) (j : Fin c) (k : Fin 1024),
      (b.add.buf 1).initialized b.job.prog.init 4 ((i.val*c+j.val)*1024+k.val) (a₁ i j k).val) :
    Maximum.Executes b.job.prog b.job.visible (fun s =>
      (∀ (i : Fin m) (j : Fin c) (k : Fin 1024),
        (b.dst.buf 0).initialized s.mem 4 ((i.val*c+j.val)*1024+k.val)
          (Transform.Table.inner (fun u => x₀ i u k) (fun u => y₀ u j k)
            (if b.acc then a₀ i j k else 0)).val) ∧
      ∀ (i : Fin m) (j : Fin c) (k : Fin 1024),
        (b.dst.buf 1).initialized s.mem 4 ((i.val*c+j.val)*1024+k.val)
          (Transform.Table.inner (fun u => x₁ i u k) (fun u => y₁ u j k)
            (if b.acc then a₁ i j k else 0)).val) := by
  refine (b.execute h (both x₀ x₁) (both y₀ y₁) (both a₀ a₁) ?_ ?_ ?_).map
    fun s out => ⟨out 0,out 1⟩
  · intro z
    match z with
    | ⟨0,_⟩ => exact hx₀
    | ⟨1,_⟩ => exact hx₁
  · intro z
    match z with
    | ⟨0,_⟩ => exact hy₀
    | ⟨1,_⟩ => exact hy₁
  · intro on z
    match z with
    | ⟨0,_⟩ => exact ha₀ on
    | ⟨1,_⟩ => exact ha₁ on

end Batch

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
