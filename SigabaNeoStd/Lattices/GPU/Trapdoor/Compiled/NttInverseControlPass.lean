import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseControl

/-!
# From a barrier of the inverse transform kernel to the addressing of a pass

After the barrier before the pass of `log_stride = s`, a thread resumes at 189
(block barrier, `s = 0, 6, 8`) or at 187 (warp barrier, `s = 2, 4`). With
`remaining = 10 - s` at least 2 the radix is 4, so instructions 189..197 fall
through to the radix-4 branch, and thread `g < 256 = tile / 4` enters its group
loop with `group = g` in `r164`. Instructions 199..215 form the shifts, masks
and stride words of the pass. The path ends at 216, the first instruction that
computes the base of the group. Instruction 340 would return to 199, not 216,
but with 256 threads every group loop runs once.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {a : Thread} {ρ : SymRegs} {s g p : ℕ}

/-- The registers at instruction 216 of the pass of `log_stride = s`, above the
loop registers: `r164 = group`, `r165 = s + 2`, the twiddle shifts
`r168 = 10 - (s + 2)` and `r171 = 10 - (s + 1)`, the masks `r170 = 2^(s+2) - 1`,
`r173 = 2^(s+1) - 1` and `r181 = 2^s - 1`, and the stride words `r175`, `r177`,
`r179` of lanes 3, 2, 1. The butterflies also read `r8`, `r21`, `r32`, `r91`
and `r147` from `control`. -/
def pass (s g p : ℕ) (ρ : SymRegs) : SymRegs :=
  (164,u g)::(165,u (s+2))::(168,u (10-(s+2)))::(170,u (2^(s+2)-1))::(171,u (10-(s+1)))::
    (173,u (2^(s+1)-1))::(175,u (3*2^s))::(177,u (2*2^s))::(179,u (1*2^s))::
    (181,u (2^s-1))::control s g p ρ

/-- Instruction 196: thread `g` owns a group. -/
theorem owns (hg : g < 256) :
    (if (u 256).toNat % 2^32 ≤ (u g).toNat % 2^32 then (1 : UInt64) else 0) = 0 := by
  have e : (u g).toNat = g := toNat_ofNat_lt (by omega)
  have e' : (u 256).toNat = 256 := rfl
  rw [e,e']
  exact ite_eq_right (by omega)

/-- Instructions 187..215: from the barrier of a pass to its group addressing. -/
theorem enter (hk : Loaded P t) (hρ : below 145 ρ = true) (hs : Ownership.Pass s)
    (hg : g < 256) (h : Abs a (resume s) (control s g p ρ)) :
    ∃ z, Lane P t R M N a z blank ∧ Abs z 216 (pass s g p ρ) := by
  have h : Reached P t R M N a 189 (control s g p ρ) := by
    by_cases w : s = 2 ∨ s = 4
    · rw [resume,ite_eq_left w] at h
      exact (Reached.start h).jump hk rfl
    · rw [resume,ite_eq_right w] at h
      exact .start h
  have h := h.run hk 0 rfl (by ntt_pass hs)
  have h := h.run hk (u 2) rfl rfl
  have h := h.op hk [u 2] (u 2) rfl rfl rfl rfl rfl
  have h := h.run hk 0 rfl rfl
  have h := h.fall hk rfl rfl
  have h := h.op hk [u 2,u 2] 0 rfl rfl rfl rfl rfl
  have h := h.fall hk rfl rfl
  have h := h.run hk 0 rfl (congrArg some (owns hg))
  have h := h.fall hk rfl rfl
  have h := h.run hk (u g) rfl rfl
  have h := h.run hk (u (s+2)) rfl (by ntt_pass hs)
  have h := h.run hk (u (s+1)) rfl (by ntt_pass hs)
  have h := h.run hk (u 4294967295) rfl rfl
  have h := h.run hk (u (10-(s+2))) rfl (by ntt_pass hs)
  have h := h.run hk (shl32 (u 4294967295) (u (s+2))) rfl rfl
  have h := h.op hk [shl32 (u 4294967295) (u (s+2))] (u (2^(s+2)-1)) rfl rfl rfl
    (by ntt_pass hs) (by ntt_pass hs)
  have h := h.run hk (u (10-(s+1))) rfl (by ntt_pass hs)
  have h := h.run hk (shl32 (u 4294967295) (u (s+1))) rfl rfl
  have h := h.op hk [shl32 (u 4294967295) (u (s+1))] (u (2^(s+1)-1)) rfl rfl rfl
    (by ntt_pass hs) (by ntt_pass hs)
  have h := h.run hk (u 3) rfl rfl
  have h := h.run hk (u (3*2^s)) rfl (by ntt_pass hs)
  have h := h.run hk (u 2) rfl rfl
  have h := h.run hk (u (2*2^s)) rfl (by ntt_pass hs)
  have h := h.run hk (u 1) rfl rfl
  have h := h.run hk (u (1*2^s)) rfl (by ntt_pass hs)
  have h := h.run hk (shl32 (u 4294967295) (u s)) rfl rfl
  have h := h.op hk [shl32 (u 4294967295) (u s)] (u (2^s-1)) rfl rfl rfl
    (by ntt_pass hs) (by ntt_pass hs)
  exact h.prune (κ := kept g p ρ)
    [(164,u g),(165,u (s+2)),(168,u (10-(s+2))),(170,u (2^(s+2)-1)),(171,u (10-(s+1))),
      (173,u (2^(s+1)-1)),(175,u (3*2^s)),(177,u (2*2^s)),(179,u (1*2^s)),(181,u (2^s-1)),
      (146,u 256),(147,u s),(148,flag s),(149,u (10-s))]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (by ntt_frame)
    (kept_lt hρ)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse
