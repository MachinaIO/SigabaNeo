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

open Transform SigabaNeo.Lattices.Trapdoor.MP12 Profile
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
abbrev SecretWords {q : ℕ} [Fact q.Prime] (src : Buffer) (M : Mem)
    (tab : Table q) (t : Secret 31) := MatrixWords src M (secretSlot t tab)

/-- The Gram cache in the current limb is a square of transformed rows. -/
theorem MatrixWords.gram {x : Fin 31 → Fin 31 → Fin 1024 → ZMod q}
    (h : ∀ (j i : Fin 31) (k : Fin 1024), src.initialized M 4 (k.val+1024*(j.val*31+i.val)) (x j i k).val) :
    MatrixWords src M x := by
  intro j i k
  rw [Nat.mul_comm _ 1024,Nat.add_comm]
  exact h j i k

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
