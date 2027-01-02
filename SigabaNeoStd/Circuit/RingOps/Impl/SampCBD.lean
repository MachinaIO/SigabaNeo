import SigabaNeoStd.Circuit.RingOps.Shapes
import SigabaNeoStd.Circuit.RingOps.Impl.SampCommon
import SigabaNeoStd.Machines.ComponentMachine.Sampler.CBD

/-!
# `SampleCBD` on column primitives

`SampleCBD⟨n, N, K, eta⟩` draws `2 eta n N` coins and writes the `n N` coefficients
`#{i < eta : c_i} − #{i < eta : c_{eta + i}}` modulo `q = 2^K − 1` in words of `K` bits. The
machine writes the templates (doubling the coin template, `extraC`), draws the coins, and for
every coefficient adds the first `eta` coins into a register modulo `q` and subtracts the next
`eta` (`innerC`): `Θ((n N (2 eta + K))²)` steps; with `n N = 0`, or `K = eta = 0`, `O(1)` steps
without coins; with `K = 0 < eta`, `Θ((n N eta)²)` steps.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler

/-- The cost `(n N (2 eta + K))²`. -/
def cbdCost : Size :=
  .mul (.mul (.mul "n" "N") (.add (.mul 2 "eta") "K")) (.mul (.mul "n" "N") (.add (.mul 2 "eta") "K"))

theorem card_bit (l : List Bool) (X : ℕ) :
    (Finset.univ.filter fun i : Fin X => SigabaNeo.CoinBlocks.bit l i).card = cntB l X := by
  rw [Finset.card_filter]; rfl

theorem card_bit_drop (l : List Bool) (X : ℕ) :
    (Finset.univ.filter fun i : Fin X => SigabaNeo.CoinBlocks.bit l (X + i)).card = cntB (l.drop X) X := by
  rw [Finset.card_filter, cntB]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [SigabaNeo.CoinBlocks.bit, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem cbd_value (K X : ℕ) (c : List Bool) (hK : K ≠ 0) :
    cbdVal K X c = (cbdCoef K X c).val % 2 ^ K := by
  have h1 := Nat.one_lt_two_pow hK
  haveI : NeZero (modQ K) := ⟨by change 2 ^ K - 1 ≠ 0; omega⟩
  have e : cbdCoef K X c = ((cntB c X : ZMod (2 ^ K - 1)) - (cntB (c.drop X) X : ZMod (2 ^ K - 1))) := by
    rw [cbdCoef, SigabaNeo.Lattices.RingSampler.cbdCoef, card_bit, card_bit_drop]; push_cast; rfl
  have hv : (cbdCoef K X c).val < 2 ^ K - 1 := ZMod.val_lt _
  rw [Nat.mod_eq_of_lt (by omega), e]
  rfl

/-- **`SampleCBD`**: one modular increment or decrement per coin,
`Θ((n N (2 eta + K))²)` steps. -/
noncomputable def SampleCBD.tm : Impl SampleCBD :=
  sampImpl4 SampleCBD SampleCBD.shaped rfl rfl rfl (fun _ _ _ _ => rfl) innerC extraC (fun X => 2 * X)
    (fun _ _ => []) (fun K X => cbdVal K X) (fun _ X => RC X) (fun K X => cbdCoef K X) 100 cbdCost
    (innerSpec_C (X := 0) (K := 1) le_rfl).noGrow (innerSpec_C (X := 0) (K := 1) le_rfl).obl
    (innerSpec_C (X := 0) (K := 1) le_rfl).wf (innerSpec_C (X := 0) (K := 1) le_rfl).pres5
    wf_extraC coinFree_extraC
    (fun K _ hK => innerSpec_C (Nat.one_le_iff_ne_zero.mpr hK))
    (fun n N K X _ _ _ => run_extraC n N K X) (fun X => ⟨by omega, le_rfl⟩)
    (fun _ _ => by simp) (fun n N K X _ _ _ => time_extraC n N K X)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun K X c hK _ => cbd_value K X c hK)

end SigabaNeo.Circuit.RingOps
