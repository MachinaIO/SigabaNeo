import SigabaNeoStd.Circuit.RingOps.Shapes
import SigabaNeoStd.Circuit.RingOps.Impl.SampCommon

/-!
# `SampleFlood` on column primitives

`SampleFlood⟨n, N, K, B⟩` draws `n N B` coins and writes the `n N` coefficients
`beVal B (block) mod (2^K − 1)` in words of `K` bits. The machine writes unary templates, draws
the coins, and for every coefficient runs Horner's rule modulo `q = 2^K − 1` over its `B` coins
(`innerH`), then shifts the `K` low bits onto the output tape: `Θ((n N (B + K))²)` steps. The
square is forced by the tape language (every primitive sweeps every tape, of total length
`Θ(n N (B + K))`). With `n N = 0`, or `K = B = 0`, it halts in `O(1)` steps; with `K = 0 < B` it
still draws the `n N B` coins and takes `Θ((n N B)²)` steps.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler

/-- The cost `(n N (B + K))²`. -/
def floodCost : Size := .mul (.mul (.mul "n" "N") (.add "B" "K")) (.mul (.mul "n" "N") (.add "B" "K"))

theorem modQ_mod_lt (K a : ℕ) (hK : K ≠ 0) : a % modQ K % 2 ^ K = a % modQ K := by
  have h1 : 1 < 2 ^ K := Nat.one_lt_two_pow hK
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by simp [modQ]; omega)) (Nat.sub_le _ _))

theorem flood_value (K X : ℕ) (c : List Bool) (hK : K ≠ 0) (hc : c.length = X) :
    bitsVal c % (2 ^ K - 1) = (floodCoef K X c).val % 2 ^ K := by
  rw [floodCoef, SigabaNeo.Lattices.RingSampler.word, ZMod.val_natCast, ← hc, CoinBlocks.beVal_eq_bitsVal, modQ_mod_lt K _ hK]

theorem sk_props : sk.WF ∧ sk.CoinFree := by
  refine ⟨?_, ?_⟩ <;> simp [sk, skipP, Prog.WF, Prog.Preserves, Prim.writes, Prog.CoinFree,
    Prog.coinFreeB]

theorem run_sk_Sp (n N K X : ℕ) : run sk (Sp n N K X) = SpH n N K X X [] := by
  rw [sk, run_skipP _ _ _ rfl, SpH]
  have h1 : Function.update (Sp n N K X) 10 (rp true (n * N * X)) = Sp n N K X :=
    Function.update_eq_self_iff.mpr rfl
  rw [h1]
  exact (Function.update_eq_self_iff.mpr rfl).symm

theorem time_sk_Sp (n N K X : ℕ) :
    exactTime sk (Sp n N K X) ≤ 2 * (Lp n N K X + 1) * (Lp n N K X + 1) := by
  rw [sk, exactTime_skipP _ _ _ rfl]
  have : 1 ≤ (Lp n N K X + 1) * (Lp n N K X + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.mul_assoc]; omega

/-- **`SampleFlood`**: Horner's rule modulo `2^K − 1` per coefficient,
`Θ((n N (B + K))²)` steps. -/
noncomputable def SampleFlood.tm : Impl SampleFlood :=
  sampImpl4 SampleFlood SampleFlood.shaped rfl rfl rfl (fun _ _ _ _ => rfl) innerH sk (fun X => X) (fun _ _ => [])
    (fun K _ c => bitsVal c % (2 ^ K - 1)) (fun _ X => RinH X) (fun K X => floodCoef K X) 2
    floodCost noGrow_innerH obl_innerH (innerSpec_H (X := 0) (le_refl 1) []).wf
    (innerSpec_H (X := 0) (le_refl 1) []).pres5 sk_props.1 sk_props.2
    (fun K _ hK => innerSpec_H (Nat.one_le_iff_ne_zero.mpr hK) [])
    (fun n N K X _ _ _ => run_sk_Sp n N K X) (fun X => ⟨le_rfl, by omega⟩)
    (fun _ _ => by simp) (fun n N K X _ _ _ => time_sk_Sp n N K X)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun K X c hK hc => flood_value K X c hK hc)

end SigabaNeo.Circuit.RingOps
