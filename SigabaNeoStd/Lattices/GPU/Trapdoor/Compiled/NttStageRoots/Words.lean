import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttData
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttResident

/-!
# Accesses of the root staging loop of both compiled transforms

Before the first barrier every thread `g` copies two multipliers and their
high Shoup words from the global tables into the shared tile, at the staged
indices `g` and `g + 256`. The index of the global table is `index << 1`.
The words below are those that `PtxSym.Block.eval` produces for the address
arithmetic of one copy.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.StageRoots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Transform

variable {i g k c : ℕ}

/-! ## Words -/

/-- `add [r4, tid]`: the index of the second copy. -/
theorem next (hg : g < 256) : low32 (256 + u g) = u (g+256) := by
  change low32 (u 256 + u g) = _
  rw [add_u (by omega),Nat.add_comm]

/-- `shl [index, 1]`: the index into the global tables. -/
theorem double (hi : i < 512) : shl32 (u i) 1 = u (Ownership.staged i) := by
  have h : i <<< 1 < 2^32 := by rw [Nat.shiftLeft_eq]; omega
  exact shl_u (x := i) (s := 1) (by decide) h

/-- `add [index, table]`, `shl [_, 2]`, `add [origin, _]`: a staged shared address. -/
theorem place (hi : i < 512) (hk : k = 1024 ∨ k = 1536) :
    low32 (u 1024 + shl32 (low32 (u i + u k)) (u 2)) = u (1024+4*(k+i)) := by
  have e : (i+k) <<< 2 = 4*(k+i) := by rw [Nat.shiftLeft_eq]; omega
  rw [add_u (by omega),shl_u (by decide) (by rw [e]; omega),e,add_u (by omega)]

/-- `setp.ge [second, 512]`: the second copy is never skipped. -/
theorem inside (hg : g < 256) :
    (if UInt64.toNat 512 % 2^32 ≤ (low32 (256 + u g)).toNat % 2^32 then (1 : UInt64) else 0) =
      0 := by
  rw [next hg,toNat_ofNat_lt (by omega)]
  refine ite_eq_right ?_
  change ¬ (512 % 2^32 ≤ (g+256) % 2^32)
  omega

/-! ## Global loads -/

section loads

variable {rows count packed p : ℕ} {heap : List Alloc} {f : Bool} {b : Ports}
  {tab : Table p} {x : ℕ → ZMod p} {d : Group rows count}

theorem power (h : Input packed heap f d b tab x) (t : Id rows count) (hi : i < 512) :
    let P := machine rows count packed heap f
    Load (P.env t) (fixedInputs b f) P.init (.sp .global) 8
      (off (u b.powers.addr + wide (shl32 (u i) 1) (u 8)) 0).toNat (factor tab f i).toNat := by
  dsimp only
  rw [double hi]
  exact h.power t (Ownership.staged_lt hi)

theorem high (h : Input packed heap f d b tab x) (t : Id rows count) (hi : i < 512) :
    let P := machine rows count packed heap f
    Load (P.env t) (fixedInputs b f) P.init (.sp .global) 4
      (off (u b.shoup.addr + wide (shl32 (u i) 1) (u 8)) 4).toNat (quotient tab f i).toNat := by
  dsimp only
  rw [double hi]
  exact h.high t (Ownership.staged_lt hi)

end loads

/-! ## Shared stores -/

section stores

variable {p : ℕ} {tab : Table p} {f : Bool} {y : ℕ → ZMod p} {N : Mem} {e : Env Reg Loc}

theorem keepPower (n : Resident tab f c y N) (arr : Tile e c) (hi : i < 512) :
    Store e N (.sp .shared) 4
      (low32 (off (low32 (u 1024 + shl32 (low32 (u i + u 1024)) (u 2))) 0)).toNat
      (factor tab f i).toNat (slot c (1024+i)) := by
  rw [place hi (.inl rfl)]
  exact (n.powers i hi).store arr (by omega)

theorem keepHigh (n : Resident tab f c y N) (arr : Tile e c) (hi : i < 512) :
    Store e N (.sp .shared) 4
      (low32 (off (low32 (u 1024 + shl32 (low32 (u i + u 1536)) (u 2))) 0)).toNat
      (quotient tab f i).toNat (slot c (1536+i)) := by
  rw [place hi (.inr rfl)]
  exact (n.shoup i hi).store arr (by omega)

end stores

/-! ## Separation -/

/-- The shared tile is disjoint from the arguments and from the heap tables. -/
theorem apart {b : Ports} {f : Bool} {l : Loc} (h : slot c i l) : ¬ fixedInputs b f l := by
  obtain ⟨j,_,rfl⟩ := h
  rintro (h|⟨_,_,h|h⟩|⟨_,h|h⟩)
  · exact h
  all_goals
    obtain ⟨_,_,e⟩ := h
    cases e

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.StageRoots
