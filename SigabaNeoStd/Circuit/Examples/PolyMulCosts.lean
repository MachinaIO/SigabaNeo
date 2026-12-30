import SigabaNeoStd.Circuit.Examples.PolyMulDirect
import SigabaNeoStd.Circuit.Examples.PolyMulParameters
import SigabaNeoStd.Circuit.Direct.Work.Compiler
import SigabaNeoStd.Circuit.Direct.Work.Ring

/-! Exact costs for both product schedules, including the validity gates of each call. -/
namespace SigabaNeo.Circuit.Examples.PolyMul
open Direct Direct.Compiler
open ExactWork (rounds)

def schoolbookCost : Size :=
  let n := Size.var "H" * 2
  let w := 2 * Size.var "L" + 8
  n * (n * (50*w*w + 77*w + 19)) + n * (41*w + 3)

def nttCost : Size :=
  let h := Size.var "H"
  let l := Size.var "L"
  let w := 2*l + 8
  4 * (h*2) * (50*w*w + 44*w + 6) + 3 * (l+1) * h * (50*w*w + 98*w + 16)

open Block in
private theorem scalarCosts {w : ℕ} (hw : 0 < w) :
    callWork library "MulAddMod" [w] = 50*w*w + 77*w + 19 ∧
    callWork library "SubMod" [w] = 41*w + 3 ∧
    callWork library "MulMod" [w] = 50*w*w + 44*w + 6 ∧
    callWork library "ButterflyGS" [w] = 50*w*w + 98*w + 16 ∧
    callWork library "ButterflyCT" [w] = 50*w*w + 98*w + 16 := by
  have ha : (addMod w).work = Cost.plus w := by
    simpa only [plusQ, modular, seq_work, pair_work, wire_work, wires_work, Nat.zero_add]
      using plusQ_work hw
  have hs : (subMod w).work = Cost.minus (w-1) := by
    simpa only [minusQ, modular, seq_work, pair_work, wire_work, wires_work, Nat.zero_add]
      using minusQ_work hw
  have hm : (mulMod w).work = 50*w*w + 24*w := by
    have hp : 2*w ≠ 0 := by omega
    simp only [mulMod, seq_work, pair_work, wire_work, mul_work, add_work, ite_eq_right hp,
      rem_work]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    rw [Nat.succ_eq_add_one, show 2*(d+1) - 1 = 2*d + 1 by omega]
    ring
  have hv (m : ℕ) : (residuesValid w m).work = m*(10*w + 1) + m*2 := by
    rw [residuesValid, seq_work, batch_work, lt_work, all_work]
  change (mulAddMod w).work + (residuesValid w 3).work = _ ∧
    (subMod w).work + (residuesValid w 2).work = _ ∧
    (mulMod w).work + (residuesValid w 2).work = _ ∧
    (butterflyGS w).work + (residuesValid w 3).work = _ ∧
    (butterflyCT w).work + (residuesValid w 3).work = _
  simp only [mulAddMod, butterflyGS, butterflyCT, seq_work, pair_work, via_work, wire_work,
    ha, hs, hm, hv, Cost.plus, Cost.minus]
  omega

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem schoolbook_work (k : ℕ) :
    (standard schoolbook k "Mul").work = schoolbookCost.eval k (productParameters.value k) := by
  let l := Nat.clog 2 k
  let w := 2*l + 8
  let n := 2^(l+1)
  obtain ⟨mulAdd, sub, _⟩ := scalarCosts (w := w) (by unfold w; omega)
  rw [standard_work schoolbook k "Mul" (a := schoolbook.algorithms.head!) rfl]
  change rounds n (fun _ ↦ rounds n (fun _ ↦ callWork library "MulAddMod" [w])) +
    rounds n (fun _ ↦ callWork library "SubMod" [w]) = _
  simp only [rounds_const, mulAdd, sub, n, pow_succ]
  rfl

theorem ntt_work (k : ℕ) :
    (standard ntt k "Mul").work = nttCost.eval k (productParameters.value k) := by
  let l := Nat.clog 2 k
  let w := 2*l + 8
  let n := 2^(l+1)
  let m := rounds n fun _ ↦ callWork library "MulMod" [w]
  let f := fun op ↦ rounds (l+1) fun _ ↦
    rounds (2^l) (fun _ ↦ callWork library op [w]) + rounds n (fun _ ↦ 0)
  obtain ⟨_, _, mul, gs, ct⟩ := scalarCosts (w := w) (by unfold w; omega)
  rw [standard_work ntt k "Mul" (a := ntt.algorithms.head!) rfl]
  change m + (m + (f "ButterflyGS" + (f "ButterflyGS" + (m + (f "ButterflyCT" + m))))) =
    4 * (2^l*2) * (50*w*w + 44*w + 6) + 3 * (l+1) * 2^l * (50*w*w + 98*w + 16)
  simp only [m, f, rounds_const, mul, gs, ct, n, pow_succ]
  ring

end SigabaNeo.Circuit.Examples.PolyMul
