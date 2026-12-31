import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseControl

/-!
# From the stores of a pass of the inverse transform kernel to the next barrier

After the four stores 334..337 a thread adds `blockDim.x = 256` to its group
`g < 256` at 338, leaves the group loop at 340 and reaches the loop latch 394.
Instructions 394..402 add 2 to `log_stride`, subtract 2 from `remaining` and
record whether the pass was local. While `remaining` is not zero the thread
returns to the loop head 176 and stops at the barrier before the next pass.
After the pass of `log_stride = 8` it leaves the loop and stops at the block
barrier 409 before the store loop.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {a : Thread} {ρ : SymRegs} {s g p : ℕ}

/-- Instruction 338: the next group of the thread. -/
theorem advance (hg : g < 256) : low32 (u g + u 256) = u (g+256) := by
  rw [← UInt64.ofNat_add]
  exact low32_ofNat (by omega)

/-- Instruction 339: that group is outside the tile. -/
theorem finished (g : ℕ) (hg : g < 256) :
    (if (u (g+256)).toNat % 2^32 < (u 256).toNat % 2^32 then (1 : UInt64) else 0) = 0 := by
  have e : (u (g+256)).toNat = g+256 := toNat_ofNat_lt (by omega)
  have e' : (u 256).toNat = 256 := rfl
  rw [e,e']
  exact ite_eq_right (by omega)

/-- Instructions 338..341: the group loop of thread `g` ends after one group. -/
theorem leave (hk : Loaded P t) (hρ : below 145 ρ = true) (hg : g < 256)
    (h : Abs a 338 ((164,u g)::control s g p ρ)) :
    Reached P t R M N a 394 (control s g p ρ) := by
  have h : Reached P t R M N a 338 ((164,u g)::control s g p ρ) := .start h
  have h := h.run hk (u (g+256)) rfl (congrArg some (advance hg))
  have h := h.run hk 0 rfl (congrArg some (finished g hg))
  have h := h.fall hk rfl rfl
  have h := h.jump hk rfl
  exact h.prune (κ := kept g p ρ) [(146,u 256),(147,u s),(148,flag s),(149,u (10-s))]
    ⟨rfl,rfl,rfl,rfl,trivial⟩ (by ntt_frame) (kept_lt hρ)

/-- Close a register value for each of the four passes that have a successor. -/
macro "ntt_inner" h:ident : tactic =>
  `(tactic| (rcases $h:ident with e | e | e | e <;> subst e <;> rfl))

/-- Instructions 338..403 and 176..185: from the stores of a pass that is not
the last one to the barrier before the next pass. -/
theorem next (hk : Loaded P t) (hρ : below 145 ρ = true) (hs : Ownership.Pass s)
    (h8 : s ≠ 8) (hg : g < 256) (h : Abs a 338 ((164,u g)::control s g p ρ)) :
    ∃ z, Lane P t R M N a z blank ∧ Abs z (barrier (s+2)) (control (s+2) g p ρ) := by
  have hi : s = 0 ∨ s = 2 ∨ s = 4 ∨ s = 6 := by
    unfold Ownership.Pass at hs
    omega
  have hn : Ownership.Pass (s+2) := by
    unfold Ownership.Pass
    omega
  have h := leave (R := R) (M := M) (N := N) hk hρ hg h
  have h := h.run hk 1 rfl (by ntt_inner hi)
  have h := h.run hk (below6 s) rfl (by ntt_inner hi)
  have h := h.run hk (below6 s) rfl (by ntt_inner hi)
  have h := h.run hk 0 rfl (by ntt_inner hi)
  have h := h.run hk (u 2) rfl rfl
  have h := h.run hk (u (s+2)) rfl (by ntt_inner hi)
  have h := h.run hk (u (10-(s+2))) rfl (by ntt_inner hi)
  have h := h.run hk 1 rfl (by ntt_inner hi)
  have h := h.run hk (flag (s+2)) rfl (by ntt_inner hi)
  have h := h.taken hk 1 rfl rfl (by decide)
  have h := h.prune (κ := kept g p ρ)
    [(146,u 256),(147,u (s+2)),(148,flag (s+2)),(149,u (10-(s+2)))]
    ⟨rfl,rfl,rfl,rfl,trivial⟩ (by ntt_frame) (kept_lt hρ)
  exact head hk hρ hn h

/-- Instructions 338..406 after the pass of stride 256: the loop ends and the
thread stops at the block barrier 409 with its launch registers. -/
theorem last (hk : Loaded P t) (hρ : below 145 ρ = true) (hg : g < 256)
    (h : Abs a 338 ((164,u g)::control 8 g p ρ)) :
    ∃ z, Lane P t R M N a z blank ∧ Abs z 409 (kept g p ρ) := by
  have h := leave (R := R) (M := M) (N := N) hk hρ hg h
  have h := h.run hk 1 rfl rfl
  have h := h.run hk 0 rfl rfl
  have h := h.run hk 0 rfl rfl
  have h := h.run hk 0 rfl rfl
  have h := h.run hk (u 2) rfl rfl
  have h := h.run hk (u 10) rfl rfl
  have h := h.run hk (u 0) rfl rfl
  have h := h.run hk 0 rfl rfl
  have h := h.run hk 0 rfl rfl
  have h := h.fall hk rfl rfl
  have h := h.run hk 0 rfl rfl
  have h := h.fall hk rfl rfl
  have h := h.jump hk rfl
  exact h.prune (κ := kept g p ρ) [] trivial (by ntt_frame) (kept_lt hρ)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse
