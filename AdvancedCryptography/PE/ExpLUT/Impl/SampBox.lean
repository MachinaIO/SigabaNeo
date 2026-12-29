import PE.ExpLUT.RunStepShape
import PE.ExpLUT.Impl.SampFlood
import PE.ExpLUT.Impl.Samp.Box

/-!
# `SampleBox` on column primitives

`SampleBox⟨n, N, K, B⟩` draws `n N B` coins and writes the `n N` coefficients
`beVal B (block) − 2^{B−1}` modulo `q = 2^K − 1` in words of `K` bits. The machine is the flooding
machine with one more phase before the coins are drawn, which computes `h = 2^{B−1} mod q` by
Horner's rule (`extraB`), and one modular subtraction of `h` per coefficient (`innerB`):
`Θ((n N (B + K))²)` steps; with `n N = 0`, or `K = B = 0`, `O(1)` steps without coins; with
`K = 0 < B`, `Θ((n N B)²)` steps.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTSamp

theorem hB_lt (K X : ℕ) (hK : K ≠ 0) : hB K X < 2 ^ K - 1 := by
  have := Nat.one_lt_two_pow hK
  exact Nat.mod_lt _ (by omega)

theorem box_value (K X : ℕ) (c : List Bool) (hK : K ≠ 0) (hc : c.length = X) :
    (bitsVal c % (2 ^ K - 1) + (2 ^ K - 1) - hB K X) % (2 ^ K - 1) =
      (boxCoef K X c).val % 2 ^ K := by
  have h1 := Nat.one_lt_two_pow hK
  haveI : NeZero (modQ K) := ⟨by change 2 ^ K - 1 ≠ 0; omega⟩
  have hh := hB_lt K X hK
  set v := (bitsVal c % (2 ^ K - 1) + (2 ^ K - 1) - hB K X) % (2 ^ K - 1) with hv
  have hvq : v < 2 ^ K - 1 := Nat.mod_lt _ (by omega)
  have hcast : ((v : ℕ) : ZMod (modQ K)) = boxCoef K X c := by
    rw [hv, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod,
      show ((2 ^ K - 1 : ℕ) : ZMod (modQ K)) = 0 from ZMod.natCast_self _, hB, ZMod.natCast_mod,
      boxCoef, ← hc, beVal_eq_bitsVal]
    push_cast; ring
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hvq, Nat.mod_eq_of_lt (by omega)]

/-- **`SampleBox`**: Horner's rule and one modular subtraction per coefficient,
`Θ((n N (B + K))²)` steps. -/
noncomputable def SampleBox.tm : Impl SampleBox :=
  sampImpl4 SampleBox SampleBox.shaped rfl rfl rfl (fun _ _ _ _ => rfl) innerB extraB (fun X => X)
    (fun K X => Circuit.Component.bitsBE (K + 1) (hB K X))
    (fun K X c => (bitsVal c % (2 ^ K - 1) + (2 ^ K - 1) - hB K X) % (2 ^ K - 1))
    (fun _ X M => RinH X M + RB M) (fun K X => boxCoef K X) 400 floodCost
    (innerSpec_B (X := 0) (K := 1) (h := 0) le_rfl (by norm_num)).noGrow
    (innerSpec_B (X := 0) (K := 1) (h := 0) le_rfl (by norm_num)).obl
    (innerSpec_B (X := 0) (K := 1) (h := 0) le_rfl (by norm_num)).wf
    (innerSpec_B (X := 0) (K := 1) (h := 0) le_rfl (by norm_num)).pres5
    wf_extraB coinFree_extraB
    (fun K X hK => innerSpec_B (Nat.one_le_iff_ne_zero.mpr hK) (hB_lt K X hK))
    (fun n N K X _ _ hK => run_extraB n N K X hK) (fun X => ⟨le_rfl, by omega⟩)
    (fun _ _ => by simp [Circuit.Component.bitsBE]) (fun n N K X _ _ hK => time_extraB n N K X hK)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun K X c hK hc => box_value K X c hK hc)

end AdvancedCryptography.ExpLUT.Arch
