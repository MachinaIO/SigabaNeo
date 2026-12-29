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
theorem env_choices : envG S κ "choices" = Sweep.splits S κ := by
  have he : envG S κ "choices" = envG S κ "b" + Nat.clog 2 (κ+1) +
      Nat.clog 2 (envG S κ "flg") + 1 :=
    (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "choices") rfl).trans rfl
  rw [he,env_flg,envD_b]
  rfl

theorem env_lgF : envG S κ "lgF" = Sweep.R S κ := by
  have he : envG S κ "lgF" = 2 * envG S κ "choices" + 6 :=
    (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "lgF") rfl).trans rfl
  rw [he,env_choices]
  rfl

theorem env_F : envG S κ "F" = Sweep.L S κ := by
  have he : envG S κ "F" = 2 ^ envG S κ "lgF" :=
    (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "F") rfl).trans rfl
  rw [he,env_lgF]
  rfl

theorem env_T : envG S κ "T" = 2 :=
  (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "T") rfl).trans rfl

theorem env_bits : envG S κ "bits" = 4 * Sweep.R S κ + 6 := by
  have he : envG S κ "bits" = 4 * envG S κ "lgF" + 6 :=
    (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "bits") rfl).trans rfl
  rw [he,env_lgF]

theorem env_rows : envG S κ "rows" = (FlatLeaf.rowCount S).evalK κ := by
  have he : envG S κ "rows" = 2 ^ (2 * envG S κ "choices" + 3) :=
    (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "rows") rfl).trans rfl
  rw [he,env_choices]
  rfl


theorem length_eq (_hS : 0 < S) {b : String} (hb : b ∈ scratchNames) :
    (scratchSize b).eval κ (envG S κ) = cap (dims S κ) (inner S κ) b := by
  simp only [scratchSize,cap]
  split_ifs with h hx hlocal
  · simp only [Size.eval,envD_N]
  · simp only [Size.eval,env_F,env_T,inner,Sweep.span_arena] <;> rfl
  · simp only [Size.eval,env_F,inner,Sweep.span_arena] <;> rfl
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
