import PE.ExpLUT.RunStripeColumns

/-! # Dimensions of the shared scratch bank -/

noncomputable section
set_option linter.overlappingInstances false
set_option maxRecDepth 100000
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

set_option maxHeartbeats 3000000 in
theorem buffers_ok (S : ℕ) : BuffersOK S := by
  intro b hb
  simp only [scratchNames,localNames,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

variable (S κ : ℕ)

theorem env_n : envG S κ "n" = envG S κ "fa" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "n") rfl).trans rfl
theorem env_F : envG S κ "F" = 8 * envG S κ "n" :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "F") rfl).trans rfl
theorem env_T : envG S κ "T" = 2 ^ (3 + 2 * Nat.clog 2 (envG S κ "flg")) :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "T") rfl).trans rfl
theorem env_lgF : envG S κ "lgF" = Nat.clog 2 (κ+1) + envG S κ "b" + 5 +
    Nat.clog 2 (envG S κ "flg") :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "lgF") rfl).trans rfl
theorem env_lgT : envG S κ "lgT" = 3 + 2 * Nat.clog 2 (envG S κ "flg") :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "lgT") rfl).trans rfl
theorem env_bits : envG S κ "bits" = 2 ^ (3 + Nat.clog 2 (envG S κ "flg")) :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "bits") rfl).trans rfl
theorem env_ticks : envG S κ "ticks" = 2 ^ (Nat.clog 2 (κ+1) + (envG S κ "b" + 5)) :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "ticks") rfl).trans rfl

theorem env_n_M : envG S κ "n" = (altPlan S κ).M := by
  rw [env_n,env_fa,env_fm,env_fb,env_fd,envD_b]
  rfl

theorem actual_params (hS : 0 < S) : Params (dims S κ) (inner S κ) (envG S κ) := by
  have a := SubGrid.parameters (D := dims S κ) (κ := κ) hS rfl
  refine ⟨envD_K S κ,?_,?_,?_,?_,?_,a.width⟩
  · rw [env_F,env_n_M,span,mul_comm _ (inner S κ).T,area,← SubGrid.inner_eq hS κ]
    rfl
  · rw [env_T,env_flg]; exact a.t
  · rw [env_lgF,env_flg,envD_b,add_assoc _ (dims S κ).b 5]
    exact a.lg
  · rw [env_lgT,env_flg]; exact a.lt
  · rw [env_n_M]; exact SubGrid.inner_eq hS κ

theorem actual_timing (hS : 0 < S) :
    SubGrid.Timing (inner S κ) (SubGrid.clockPlan S κ) (envG S κ) := by
  have ti := SubGrid.timing S κ hS
  refine ⟨ti.period,ti.le,?_,?_⟩
  · rw [env_bits,env_flg]; exact ti.bits
  · rw [env_ticks,envD_b]; exact ti.ticks

theorem length_eq (hS : 0 < S) {b : String} (hb : b ∈ scratchNames) :
    (scratchSize b).eval κ (envG S κ) = cap (dims S κ) (inner S κ) b := by
  have hp := actual_params S κ hS
  simp only [scratchSize,cap]
  split_ifs with h hx hlocal
  · simp only [Size.eval,envD_N]
  · simp only [Size.eval,hp.f,hp.t]
  · simp only [Size.eval,hp.f]
  · simp [scratchNames,hx,hlocal] at hb
    simp at h
    tauto

theorem initial_bytes (hS : 0 < S) {b : String} (hb : b ∈ scratchNames) :
    Array.replicate ((scratchSize b).eval κ (envG S κ)) 0 =
      bytes (inner S κ) (fun _ _ => 0 : Bank (dims S κ)) b := by
  rw [length_eq S κ hS hb]
  apply Array.ext
  · simp
  · intro i h i'
    simp [bytes]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
