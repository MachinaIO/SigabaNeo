import PE.ExpLUT.Practical.PackedSampler.Lifetime
import PE.ExpLUT.Practical.PackedSampler.Stage

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

open PackedEval (peakBlocks blockBytes)
abbrev tileBound := 10534256640

theorem tile_numbers :
    setupPlan.peak = 646840320 ∧ encPlan.peak = 4194304 ∧
    keyPlan.peak = 4212654080 ∧ (decPlan 4).peak = 4839178240 ∧
    secrets+blocksBytes 60+blocksBytes (peakBlocks 0)=9708503040 ∧
    secrets+blocksBytes (peakBlocks 4)=tileBound ∧ tileBound≤PackedEval.cap := by
  decide +kernel

theorem good_plans (hn : 1≤n) (hu : n≤4) :
    setupPlan.valid ∧ encPlan.valid ∧ keyPlan.valid ∧ (decPlan n).valid := by
  simp [Life.valid,block,signed,lift,keyFrames,imagePlan,extensionPlan,
    setupPlan,encPlan,keyPlan,decPlan,poly,N,M,W,L,K];omega

theorem dec_max (hn : 1≤n) (hu : n≤4) :
    (decPlan n).peak≤(decPlan 4).peak ∧
    blocksBytes (peakBlocks n)≤blocksBytes (peakBlocks 4) := by
  interval_cases n <;> decide +kernel

theorem tile_guards (hn : 1≤n) (hu : n≤4) (hl : l≤secrets) :
    setupPlan.guarded l ∧ encPlan.guarded l ∧ keyPlan.guarded l ∧
    (decPlan n).guarded l ∧
    l+blocksBytes 60+blocksBytes (peakBlocks 0)≤PackedEval.cap ∧
    l+blocksBytes (peakBlocks n)≤PackedEval.cap := by
  obtain ⟨hs,he,hk,hd⟩ := good_plans hn hu
  have hd' := (dec_max hn hu).1
  have hm := (dec_max hn hu).2
  exact ⟨Life.fits _ _ hs ((Nat.add_le_add_right hl _).trans (by decide +kernel)),
    Life.fits _ _ he ((Nat.add_le_add_right hl _).trans (by decide +kernel)),
    Life.fits _ _ hk ((Nat.add_le_add_right hl _).trans (by decide +kernel)),
    Life.fits _ _ hd ((Nat.add_le_add hl hd').trans (by decide +kernel)),
    (Nat.add_le_add_right (Nat.add_le_add_right hl _) _).trans (by decide +kernel),
    (Nat.add_le_add hl hm).trans (by decide +kernel)⟩

/-- Apply the per-allocation evaluation guard with the prefetch still
alive offline, and up to four shared ciphertext keys in either case. -/
theorem allow {count bytes used live bound limit : ℕ} (h : live+bound≤limit)
    (hb : 0<bytes) (ht : used+count*bytes≤bound) :
    live+used≤limit ∧ count≤(limit-(live+used))/bytes :=
  ⟨by omega,(Nat.le_div_iff_mul_le hb).mpr (by omega)⟩

theorem evaluation_guard {count bytes used extra : ℕ} (hn : n≤4) (hl : l≤secrets)
    (he : extra ≤ (if n=0 then blocksBytes 60 else 0))
    (_hc : 0<count) (hb : 0<bytes) (ht : used+count*bytes≤blocksBytes (peakBlocks n)) :
    l+extra+used≤PackedEval.cap ∧
      count≤(PackedEval.cap-(l+extra+used))/bytes := by
  have h : l+extra+blocksBytes (peakBlocks n)≤PackedEval.cap := by
    split at he
    · subst n
      have ho := (tile_guards (n:=1) (by decide) (by decide) hl).2.2.2.2.1
      exact (Nat.add_le_add_right (Nat.add_le_add_left he l) _).trans ho
    · have ho := (tile_guards (n:=n) (by omega) hn hl).2.2.2.2.2
      rw [Nat.eq_zero_of_le_zero he,Nat.add_zero];exact ho
  exact allow h hb ht

theorem peak_guards (hn : 1≤n) (hu : n≤4) :
    secrets+setupPlan.peak≤tileBound ∧ secrets+encPlan.peak≤tileBound ∧
    secrets+keyPlan.peak≤tileBound ∧ secrets+(decPlan n).peak≤tileBound ∧
    secrets+blocksBytes 60+blocksBytes (peakBlocks 0)≤tileBound ∧
    secrets+blocksBytes (peakBlocks n)≤tileBound := by
  obtain ⟨h,h'⟩ := dec_max hn hu
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,
    (Nat.add_le_add_left h secrets).trans (by decide +kernel),by decide +kernel,
    (Nat.add_le_add_left h' secrets).trans (by decide +kernel)⟩

/-- Concurrent device payload, with the sampler stages charged only
during their actual lifetime. This is separate from the Tile check. -/
theorem device_budget :
    tileBound+queueDevice+ringObject+tablesObject < 10*2^30 ∧
    secrets+keyPlan.peak+4072586900+ringObject+tablesObject < 8*2^30 := by
  decide +kernel

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
