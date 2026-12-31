import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Gram

/-!
# Arrays shared by the key, proposal and online launches

All matrices in the sampler store the coefficient last. A transfer
preserves the physical positions, including for a later launch that
uses a transposed or conjugated view.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Transform SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

variable {m n q : ℕ} {src dst : Buffer} {M N : Mem}

/-- The stored words before a view changes the indexing. -/
def MatrixWords (src : Buffer) (M : Mem) (x : Fin m → Fin n → Fin 1024 → ZMod q) :=
  ∀ (j : Fin m) (i : Fin n) (k : Fin 1024),
    src.initialized M 4 ((j.val*n+i.val)*1024+k.val) (x j i k).val

theorem MatrixWords.transfer {x : Fin m → Fin n → Fin 1024 → ZMod q}
    (h : MatrixWords src M x) (link : src.Feeds M dst N 4 (m*n*1024) 0 0) :
    MatrixWords dst N x := by
  intro j i k
  have a := Nat.mul_le_mul_right n (show j.val+1 ≤ m from j.isLt)
  rw [Nat.succ_mul] at a
  exact link.atZero (by omega) (h j i k)

/-- The secret cache is stored digit first, for either transform table. -/
abbrev SecretWords {w q : ℕ} [Fact q.Prime] (src : Buffer) (M : Mem)
    (tab : Table q) (t : Secret w) := MatrixWords src M (secretSlot t tab)

/-- The Gram cache in the current limb is a square of transformed rows. -/
theorem MatrixWords.gram {w : ℕ} {x : Fin w → Fin w → Fin 1024 → ZMod q}
    (h : ∀ (j i : Fin w) (k : Fin 1024), src.initialized M 4 (k.val+1024*(j.val*w+i.val)) (x j i k).val) :
    MatrixWords src M x := by
  intro j i k
  rw [Nat.mul_comm _ 1024,Nat.add_comm]
  exact h j i k

namespace ImageProduct

variable {digits : ℕ} {v : Buffer}

/-- One limb in the contiguous order of the public and secret products. -/
def Rows {q : ℕ} [Fact q.Prime] (v : Buffer) (M : Mem) (tab : Table q)
    (f : Fin 136 ⊕ Fin digits → Negacyclic (ZMod q) 1024) : Prop :=
  ∀ (j : Fin (136+digits)) (k : Fin 1024), v.initialized M 4 (j.val*1024+k.val)
    (tab.transform (f (finSumFinEquiv.symm j)) k).val

section
variable [Fact q.Prime] {tab : Table q}
    {x : Fin 136 ⊕ Fin digits → Negacyclic (ZMod q) 1024}

theorem Rows.top (h : Rows v M tab x)
    (link : v.Feeds M dst N 4 (136*1024) 0 0) (j : Fin 136) (k : Fin 1024) :
    dst.initialized N 4 (j.val*1024+k.val) (tab.transform (x (.inl j)) k).val := by
  have w := h (finSumFinEquiv (.inl j)) k
  rw [Equiv.symm_apply_apply] at w
  exact link.atZero (by omega) w

theorem Rows.bottom (h : Rows v M tab x)
    (link : v.Feeds M dst N 4 (digits*1024) (136*1024) 0) (j : Fin digits) (k : Fin 1024) :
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
    (right : ∀ (j : Fin digits) (k : Fin 1024), v.initialized M 4 (136*1024+(j.val*1024+k.val))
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

theorem Rows.transfer (h : Rows v M tab x) (link : v.Feeds M dst N 4 ((136+digits)*1024) 0 0) :
    Rows dst N tab x :=
  fun i k => link.atZero (by omega) (h i k)

end

end ImageProduct

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
