import PE.Impl.ExpLUT.Asymptotic.KeyBounds
import PE.Impl.ExpLUT.Prog.DecMachineProg
import PE.Impl.ExpLUT.Prog.EncMachine
import PE.Impl.ExpLUT.Prog.KeyTimeFront
import PE.PublicHeader

/-! # The five ExpLUT machines at each security index

The underlying compiler uses the fixed internal parameter word. The public implementation
translates the index-dependent parameter header on every call. Both stages are clocked machines.
-/

namespace AdvancedEncryption.ExpLUT.Asymptotic

open SigabaNeo SigabaNeo.Tape Cslib Cslib.Probability
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram Prog

noncomputable def internalImpl (n : ℕ) : Impl PE.sig where
  machine
    | .setup => setupMP (binSampler (dims n))
    | .keyGen => KeyCore.keyMB (dims n) (boxBits n) (acceptRadius n) predLen
    | .enc => EncW.encMP (dims n) 16 6 (floodBits n)
    | .dec => DecM.decMP (dims n) predLen
    | .eval => evalMachineX
  deterministic a h := by
    cases a
    all_goals first
      | exact absurd h (by decide)
      | exact XProg.deterministic_toMachineT _ (DecM.coinFree_decProgram _) _ _ _
      | exact evalMachineX_deterministic

noncomputable def implementation (n : ℕ) : Impl PE.sig :=
  PublicHeader.impl (univ w8) params (familyParams n) (internalImpl n)

theorem expressive (n : ℕ) : Expressive (univ w8) (familyParams n) (implementation n) :=
  PublicHeader.expressive _ _ _ _ (Prog.expressive (internalImpl n) rfl)

theorem enc_spec (n : ℕ) :
    EncSpec (dims n) (cbdR (dims n) 16) (cbdR (dims n) 16) (floodR (dims n) (floodBits n))
      ((internalImpl n).machine .enc) := by
  have hN := ring_degree_lower n
  have h1 : 0 < (n+1)^2 := by positivity
  have h2 : 2^22 ≤ (dims n).N := by omega
  exact EncW.encSpec_encMP _ (by decide) (by change 6 ≤ modulusBits n; unfold modulusBits; omega)
    (by decide) (by change floodBits n < modulusBits n; unfold floodBits modulusBits; omega)
    (by change 0 < 22; decide) (by omega) (by change 2^14*128 ≤ 2*(dims n).N; omega)

theorem key_spec (n : ℕ) : KeySpec (dims n) (keyBox n) predLen ((internalImpl n).machine .keyGen) := by
  obtain ⟨hB,hBK,hr,hq,hcount⟩ := key_bounds n
  have hw : 2^(dims n).b ≤ (dims n).q :=
    (Nat.pow_le_pow_right (by decide) (show 22 ≤ boxBits n by unfold boxBits; omega)).trans hB
  rw [keyBox_def]
  intro msk C hC
  change (KeyCore.keyMB ..).run _ = _
  rw [KeyCore.run_keyMB_short _ _ _ _ _ (KeyCore.length_keyInput_le _ _ _ _ hC)]
  exact KeyCore.keySpec_keyMP _ rfl hw _ _ _ hB hBK hr hq hcount msk C hC

theorem impl_spec (n : ℕ) : ImplSpec (dims n) (keyBox n) predLen (internalImpl n)
    (cbdR (dims n) 16) (cbdR (dims n) 16) (floodR (dims n) (floodBits n)) where
  setup := setupSpec_setupMP _
  key := key_spec n
  keyLong := KeyCore.keyLongSpec_keyMB (dims n) (boxBits n) (acceptRadius n) predLen
  enc := enc_spec n
  eval := rfl

theorem dec_spec (n : ℕ) : DecSpec (dims n) predLen ((internalImpl n).machine .dec) :=
  DecM.decSpec_decMP _ rfl _

end AdvancedEncryption.ExpLUT.Asymptotic
