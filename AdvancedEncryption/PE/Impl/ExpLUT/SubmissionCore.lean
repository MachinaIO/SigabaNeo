import PE.Impl.ExpLUT.Prog.KeyTimeFront
import PE.Impl.ExpLUT.Prog.EncTimeConf
import PE.Impl.ExpLUT.Prog.EncTightFront
import PE.Impl.ExpLUT.Prog.SetupConf
import PE.Impl.ExpLUT.Prog.SetupTight
import PE.Impl.ExpLUT.Prog.DescTightEnc
import PE.Impl.ExpLUT.Prog.TapeEncTime
import PE.Impl.ExpLUT.Prog.KeyBoxW
import PE.Impl.ExpLUT.AH.Correct
import PE.Impl.ExpLUT.AH.RedCompsR
import PE.Impl.ExpLUT.AH.Flood
import SigabaNeo.Trusted.Submission
/-!
# Assembling the ExpLUT submission from its parts

The implementation `implE decM` uses the finished machines `setupMP (binSampler Dc)`
(`SetupSpec`, clock `≤ 2^242`, description `≤ 2^249`), `keyMachine` (`KeySpec`, `KeyLongSpec`,
clock `≤ 2^508`, description `≤ 2^620`), `EncConf.encMachine` (`EncSpec`, clock `≤ 2^253` by `EncConf.time_encMachine_tight`,
description `≤ 2^744`) and
`evalMachineX`, with a deterministic `Dec` machine `decM`.

* **`spec_of_parts`** proves the finite certificate with any upper bound `N` on `PE.cost`,
  from `DecSpec Dc predLen decM` and reduction components `RawComps` whose constant satisfies
  `64 · 2^256 · const ≤ 2^1155`;
* `cost_implE_le`: the cost from the clocks and description lengths of `Dec`.
-/

namespace AdvancedEncryption.ExpLUT.Sub

open SigabaNeo SigabaNeo.Lattices AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram
open AdvancedEncryption.ExpLUT AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Params

/-- Required bit bound for the original single-size numerical reduction. -/
abbrev kbE : ℕ := 1155

/-! ### The implementation -/

/-- The implementation with the `Dec` machine `decM`. -/
noncomputable def implE (decM : Machine) (hdet : decM.Deterministic) : Impl PE.sig where
  machine
    | .setup => setupMP (binSampler Dc)
    | .enc => TapeEnc.encMachineP
    | .keyGen => KeyCore.keyMachine
    | .dec => decM
    | .eval => evalMachineX
  deterministic a h := by
    cases a
    all_goals first
      | exact absurd h (by decide)
      | exact hdet
      | exact evalMachineX_deterministic

/-- `PE.cost` at `params` (one run of each algorithm) from bounds on each machine. -/
theorem cost_le_parts {impl : Impl PE.sig} {a b c d e f g h : ℕ}
    (ha : (impl.machine .setup).time ≤ a) (hb : (impl.machine .keyGen).time ≤ b)
    (hc : (impl.machine .enc).time ≤ c) (hd : (impl.machine .dec).time ≤ d)
    (he : (impl.machine .setup).descLen ≤ e) (hf : (impl.machine .keyGen).descLen ≤ f)
    (hg : (impl.machine .enc).descLen ≤ g) (hh : (impl.machine .dec).descLen ≤ h) :
    PE.cost params impl ≤ a + 1 * b + 1 * (c + d) + (e + f + g + h) := by
  unfold PE.cost
  show _ + 1 * _ + 1 * (_ + _) + _ ≤ _
  gcongr

section
variable (decM : Machine) (hdet : decM.Deterministic)

theorem implE_setup : (implE decM hdet).machine .setup = setupMP (binSampler Dc) := rfl
theorem implE_enc : (implE decM hdet).machine .enc = TapeEnc.encMachineP := rfl
theorem implE_key : (implE decM hdet).machine .keyGen = KeyCore.keyMachine := rfl
theorem implE_dec : (implE decM hdet).machine .dec = decM := rfl
theorem implE_eval : (implE decM hdet).machine .eval = evalMachineX := rfl

theorem setupSpec_Dc : SetupSpec Dc (χbin Dc) (setupMP (binSampler Dc)) :=
  setupSpec_setupMP (binSampler Dc)

theorem implSpec_implE :
    ImplSpec Dc kbDc predLen (implE decM hdet) χc χc χfl where
  setup := setupSpec_Dc
  enc := TapeEnc.encSpec_encMachineP
  key := KeyCore.keySpec_keyMachine
  keyLong := KeyCore.keyLongSpec_keyMachine
  eval := rfl

/-- **Correctness** given the `Dec` specification. -/
theorem correct_implE (hD : DecSpec Dc predLen decM) :
    Correct (univ w8) params (implE decM hdet) :=
  correct_of_specs (L := predLen) setupSpec_Dc TapeEnc.encSpec_encMachineP KeyCore.keySpec_keyMachine hD
    rfl le_rfl

/-- **Expressiveness.** -/
theorem expressive_implE : Expressive (univ w8) params (implE decM hdet) :=
  expressive _ rfl

/-- **Attribute hiding** from circular Ring-LWE at `1155` bits, given the reduction's components. -/
theorem attributeHiding_implE (rc : RawComps Dc kbDc predLen (implE decM hdet) χfl)
    (hC : 64 * ((2 : ℝ) ^ 128) ^ 2 * ((rc.toRedComps nDc encLen_le_nDc).const : ℝ) ≤
      (2 : ℝ) ^ 1155)
    (hard : PE.PointwiseHard (circularProblem (circParamsD Dc)) kbE) :
    AttributeHiding (univ w8) params (implE decM hdet) := by
  have hI := implSpec_implE decM hdet
  have hpos : (0 : ℝ) < (rc.toRedComps nDc encLen_le_nDc).const := by
    have : 0 < (rc.toRedComps nDc encLen_le_nDc).const := by
      unfold RedComps.const chainConst; omega
    exact_mod_cast this
  exact attributeHiding_Dc' hI kbCover_Dc kbE _ hpos hC hard fun A Dm _ =>
    redMachine_of_comps (rc.toRedComps nDc encLen_le_nDc) hI.eval le_rfl le_rfl A Dm

/-- The cost from the four clocks and description lengths. -/
theorem cost_implE_le {T S : ℕ} (hT : decM.time ≤ T) (hS : decM.descLen ≤ S) :
    PE.cost params (implE decM hdet) ≤
      2 ^ 241 + 1 * 2 ^ 508 + 1 * (2 ^ 253 + T) + (2 ^ 233 + 2 ^ 620 + 2 ^ 325 + S) := by
  have hmb : Dc.mb = 3 * 2 ^ 40 + 408 := by
    show mbar = _
    rw [mbar_def, Kc_def]; norm_num [en]
  have hK : Dc.K = 2 ^ 16 := by show Kc = _; rw [Kc_def]
  have hs : ((implE decM hdet).machine .setup).time ≤ 2 ^ 241 := by
    rw [implE_setup]; exact time_setupMP_conf_tight Dc rfl hK rfl hmb
  have hsd : ((implE decM hdet).machine .setup).descLen ≤ 2 ^ 233 := by
    rw [implE_setup]; exact descLen_setupMP_conf_tight Dc rfl hK rfl hmb
  have hk : ((implE decM hdet).machine .keyGen).time ≤ 2 ^ 508 := by
    rw [implE_key]; exact KeyCore.time_keyMachine
  have hkd : ((implE decM hdet).machine .keyGen).descLen ≤ 2 ^ 620 := by
    rw [implE_key]; exact KeyCore.descLen_keyMachine
  have he : ((implE decM hdet).machine .enc).time ≤ 2 ^ 253 := by
    rw [implE_enc]; exact TapeEnc.time_encMachineP
  have hed : ((implE decM hdet).machine .enc).descLen ≤ 2 ^ 325 := by
    rw [implE_enc]; exact TapeEnc.descLen_encMachineP
  have hd : ((implE decM hdet).machine .dec).time ≤ T := by rw [implE_dec]; exact hT
  have hdd : ((implE decM hdet).machine .dec).descLen ≤ S := by rw [implE_dec]; exact hS
  exact cost_le_parts hs hk he hd hsd hkd hed hdd

end

/-- The numerical certificate at the original 128-bit public parameters. -/
def ConcreteResult (decM : Machine) (hdet : decM.Deterministic) (N : ℕ) : Prop :=
  (Correct (univ w8) params (implE decM hdet) ∧
    (PE.PointwiseHard (circularProblem (circParamsD Dc)) kbE →
      AttributeHiding (univ w8) params (implE decM hdet)) ∧
    Expressive (univ w8) params (implE decM hdet)) ∧
  PE.cost params (implE decM hdet) ≤ N

theorem spec_of_parts (decM : Machine) (hdet : decM.Deterministic) (N : ℕ)
    (hD : DecSpec Dc predLen decM)
    (rc : RawComps Dc kbDc predLen (implE decM hdet) χfl)
    (hC : 64 * ((2 : ℝ) ^ 128) ^ 2 * ((rc.toRedComps nDc encLen_le_nDc).const : ℝ) ≤
      (2 : ℝ) ^ 1155)
    (hN : PE.cost params (implE decM hdet) ≤ N) :
    ConcreteResult decM hdet N := by
  exact ⟨⟨correct_implE decM hdet hD, attributeHiding_implE decM hdet rc hC,
    expressive_implE decM hdet⟩, hN⟩

end AdvancedEncryption.ExpLUT.Sub
