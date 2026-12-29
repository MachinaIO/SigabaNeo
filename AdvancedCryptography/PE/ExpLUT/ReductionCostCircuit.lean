import PE.ExpLUT.ReductionCostOverhead
import PE.ExpLUT.ReductionAssembleClosed

/-!
# Cost of the reduction circuit

The algorithm description uses the transformed source body. Its exact work uses the
transformed expanded body. We bound these separately and charge the setup and the final
selection check once each for their description and work together.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Cost

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost
open SigabaNeo.Program

private theorem algorithm_bounds {A : Implementation} {a : Algorithm} {M : ℕ}
    (hd : descLen A ≤ M) (ha : a ∈ A.algorithms) :
    nodeLen a.body ≤ M ∧ a.inputs.length ≤ M ∧ (∀ x ∈ a.inputs, x.length ≤ M) ∧
      ((a.outputs.map (ap ++ ·)).map (1 + ·.length)).sum ≤ 2 * M := by
  have h := List.le_sum_of_mem (List.mem_map_of_mem (f := fun b : Algorithm ↦
    1 + b.name.length + nodeLen b.body + ((b.inputs ++ b.outputs).map (1 + ·.length)).sum) ha)
  rw [descLen_eq, algorithmsLen] at hd
  rw [List.map_append, List.sum_append] at h
  have hi := strs_count a.inputs
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro x hx
    exact (strs_len a.inputs x hx).trans (by omega)
  · rw [List.map_map]
    refine (sum_map_le_mul 2 _ (fun x : String ↦ 1 + x.length) a.outputs ?_).trans
      (Nat.mul_le_mul_left _ (by omega))
    intro x _
    simp only [Function.comp_apply, String.length_append, show ap.length = 1 from rfl]
    omega

private theorem main_charge {C : Consts} {M D k : ℕ} {A : Implementation} {a : Algorithm}
    (h : Resources C (rcircuit C A k a) M D) (ha : a ∈ A.algorithms)
    (hd : descLen A ≤ M) (hq : (opre A).length ≤ M)
    (hw : exactWork A k (A.body a) (A.sizeEnv k) ≤ M)
    (hiBits : Program.inputBits A k a.inputs ≤ M) :
    algorithmsLen (rcircuit C A k a).algorithms +
      exactWork (rcircuit C A k a) k ((rcircuit C A k a).body (mainAlg C A k a))
        ((rcircuit C A k a).sizeEnv k) ≤
      (16 + 2 * M) + (1 + D + (2 * M + 3) * allowance M) + (1 + 2 * allowance M) +
        5 * (factor M D + 1) * (M + 1) ^ 2 * M + factor M D * M := by
  obtain ⟨hb, hi, hx, hout⟩ := algorithm_bounds hd ha
  have hs := setup_charge h k (A.sizeEnv k) A a.inputs
    (fun b hb => (Program.inputBits_bound A k hb).trans hiBits) hd hi hx
  have hc := check_charge h k (A.sizeEnv k)
  have hl := (len_top (A := A) (handle_len h _ hq) a.body).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) 2)) hb)
  have ht := (work_top (Asm.hosts_rcircuit C A k a) rfl (factor_pos M D) (refs_ok C A _)
    (handle_work h A _ hq hd k) (A.body a) (A.sizeEnv k) (inv_body A ha) hw).trans
    (Nat.mul_le_mul_left _ hw)
  unfold charge at hs hc
  rw [Asm.sizeEnv_rcircuit, Body.body_rcircuit, work_seq,
    show (rcircuit C A k a).algorithms = [mainAlg C A k a] from rfl]
  simp only [algorithmsLen, mainAlg, len_seq, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, show "main".length = 4 from rfl,
    show "r.x".length = 3 from rfl, show "r.xl".length = 4 from rfl]
  omega

/-- The reduction around an existing adversary algorithm stays within the common envelope. -/
theorem circuit_bound {C : Consts} {M D : ℕ} {A : Program 3} {a : Algorithm}
    (h : Resources C (rcircuit C A.circuit A.κ a) M D) (hM : A.cost + 2 ≤ M)
    (ha : A.circuit.algorithm? A.alg = some a) :
    (⟨rcircuit C A.circuit A.κ a, "main", A.κ⟩ : Program 0).cost ≤ overhead M D := by
  rw [A.cost_eq ha] at hM
  have hd : descLen A.circuit ≤ M := by omega
  have hw : exactWork A.circuit A.κ (A.circuit.body a) (A.circuit.sizeEnv A.κ) ≤ M := by omega
  have hq : (opre A.circuit).length ≤ M := by
    have := pre_length A.circuit
    rw [opre, String.length_append, show "o".length = 1 from rfl]
    omega
  have hm := main_charge h (List.mem_of_find?_eq_some ha) hd hq hw (by omega)
  have hIn : Program.inputBits (rcircuit C A.circuit A.κ a) A.κ
      (mainAlg C A.circuit A.κ a).inputs ≤ 2 * (M * M) := by
    let env := (rcircuit C A.circuit A.κ a).sizeEnv A.κ
    have hx := h.shape "r.x" (by decide) A.κ env
    have hl := h.shape "r.xl" (by decide) A.κ env
    simp only [Program.inputBits, shapes, show (mainAlg C A.circuit A.κ a).inputs =
      ["r.x", "r.xl"] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hx.1 hx.2) (Nat.mul_le_mul hl.1 hl.2)
  have hg := (descLen_host (A := A.circuit) (handle_len h _ hq)
    (rcircuit C A.circuit A.κ a) (ownBuffers C) rfl rfl rfl).trans
    (Nat.add_le_add (Nat.add_le_add_right (buffers_len h) _)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) 3)))
  rw [Program.cost_eq _ (Asm.algorithm?_rcircuit C A.circuit A.κ a)]
  dsimp only [overhead]
  omega

end AdvancedCryptography.ExpLUT.Red.Cost

end
