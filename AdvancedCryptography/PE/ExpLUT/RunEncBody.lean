import PE.ExpLUT.RunEncSteps

noncomputable section

noncomputable section

/-!
# Running `enc`: the body and the statements of its parts

The body of `enc` with its subcircuits expanded, cut into parts: the parsing of the input
(`encHead`), the samplers (`encSamp`), `b = s B + e_b` (`encPre`), the bodies of the three loops
(`encL1`, `encL2`, `encL3`), `c₀` and `c_m` (`encTail`) and the output (`encEnd`).

The computation runs on stores that hold the key `mp`, `sv = (s, 1)`, `one = 1` and the
ciphertext buffer `ct` (`Inv`). The statements of the runs of the parts (`*Stmt`) are proved in
`RunEnc*` and put together in `RunEncRun`.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim
open AdvancedCryptography.PE.BranchingProgram

/-! ### The body -/

/-- The parsing of the input and the constant `one`. -/
def encHead : List Node := [
  .call ⟨Field, Field.tm⟩ ["Ein", "Wl", 4, 1, "Lmpk", 1] [{ buf := "ein", idx := { base := 0, terms := [] } }, { buf := "xlen", idx := { base := 0, terms := [] } }] [{ buf := "wM", idx := { base := 0, terms := [] } }, { buf := "flen", idx := { base := 0, terms := [] } }, { buf := "fok", idx := { base := 0, terms := [] } }],
  .call ⟨Pack, Pack.payloadTM⟩ [(.mul "P" "N"), "K"] [{ buf := "wM", idx := { base := 0, terms := [] } }] [{ buf := "mpk", idx := { base := 0, terms := [] } }],
  .call ⟨Field, Field.tm⟩ ["Ein", "Wl", 4, 2, "Lx", 1] [{ buf := "ein", idx := { base := 0, terms := [] } }, { buf := "xlen", idx := { base := 0, terms := [] } }] [{ buf := "wX", idx := { base := 0, terms := [] } }, { buf := "flen", idx := { base := 0, terms := [] } }, { buf := "fok", idx := { base := 0, terms := [] } }],
  .call ⟨Pack, Pack.payloadTM⟩ [.kappa, 8] [{ buf := "wX", idx := { base := 0, terms := [] } }] [{ buf := "xb", idx := { base := 0, terms := [] } }],
  .call ⟨Field, Field.tm⟩ ["Ein", "Wl", 4, 3, 1, 1] [{ buf := "ein", idx := { base := 0, terms := [] } }, { buf := "xlen", idx := { base := 0, terms := [] } }] [{ buf := "wU", idx := { base := 0, terms := [] } }, { buf := "flen", idx := { base := 0, terms := [] } }, { buf := "fok", idx := { base := 0, terms := [] } }],
  .copy { buf := "mu", idx := { base := 0, terms := [] } } { buf := "wU", idx := { base := 0, terms := [] } } 1,
  .call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 1, 0] [{ buf := "zbit", idx := { base := 0, terms := [] } }] [{ buf := "one", idx := { base := 0, terms := [] } }]]

/-- The samplers: `s` and the errors. -/
def encSamp : List Node := [
  .call ⟨SampleCBD, SampleCBD.tm⟩ [1, "N", "K", "eta"] [] [{ buf := "sv", idx := { base := 0, terms := [] } }],
  .copy { buf := "sv", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .call ⟨SampleCBD, SampleCBD.tm⟩ ["BC", "N", "K", "eta"] [] [{ buf := "ct", idx := { base := 0, terms := [] } }],
  .call ⟨SampleCBD, SampleCBD.tm⟩ [(.mul "J2" "C2"), "N", "K", "eta"] [] [{ buf := "ct", idx := { base := (.mul "ch" "N"), terms := [] } }],
  .call ⟨SampleFlood, SampleFlood.tm⟩ [(.mul "b" "CD"), "N", "K", "fl"] [] [{ buf := "ct", idx := { base := (.mul "cca" "N"), terms := [] } }],
  .call ⟨SampleFlood, SampleFlood.tm⟩ [(.mul .kappa "C2"), "N", "K", "fl"] [] [{ buf := "ct", idx := { base := (.mul "ccb" "N"), terms := [] } }],
  .call ⟨SampleFlood, SampleFlood.tm⟩ [(.mul .kappa "CD"), "N", "K", "fl"] [] [{ buf := "ct", idx := { base := (.mul "cci" "N"), terms := [] } }],
  .call ⟨SampleFlood, SampleFlood.tm⟩ ["C2", "N", "K", "fl"] [] [{ buf := "ct", idx := { base := (.mul "cc0" "N"), terms := [] } }],
  .call ⟨SampleCBD, SampleCBD.tm⟩ [1, "N", "K", "eta"] [] [{ buf := "ct", idx := { base := (.mul "ccm" "N"), terms := [] } }]]

/-- `b = s B + e_b`. -/
def encPre : List Node := [
  .call ⟨VecMat, VecMat.tm⟩ [2, "BC", "N", "K"] [{ buf := "sv", idx := { base := 0, terms := [] } }, { buf := "mpk", idx := { base := 0, terms := [] } }] [{ buf := "sB", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ ["BC", "N", "K"] [{ buf := "sB", idx := { base := 0, terms := [] } }, { buf := "ct", idx := { base := 0, terms := [] } }] [{ buf := "ct", idx := { base := 0, terms := [] } }]]

/-- The body of the first loop (the helpers). -/
def encL1 : List Node := [
  .call ⟨Aut, Aut.tm⟩ [1, "N", "K", "W", (.pow2 "t"), 0] [{ buf := "sv", idx := { base := 0, terms := [] } }] [{ buf := "sw", idx := { base := 0, terms := [] } }],
  .copy { buf := "sw", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "one", idx := { base := 0, terms := [] } }, { buf := "sw", idx := { base := 0, terms := [] } }] [{ buf := "g2", idx := { base := 0, terms := [] } }],
  .call ⟨VecMat, VecMat.tm⟩ [2, "C2", "N", "K"] [{ buf := "sv", idx := { base := 0, terms := [] } }, { buf := "mpk", idx := { base := (.mul "oH" "N"), terms := [("t", (.mul (.mul 2 "M4") "N"))] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
  .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "x1", idx := { base := 0, terms := [] } }, { buf := "g2", idx := { base := 0, terms := [] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x1", idx := { base := 0, terms := [] } }, { buf := "ct", idx := { base := (.mul "ch" "N"), terms := [("t", (.mul (.mul 2 "C2") "N"))] } }] [{ buf := "ct", idx := { base := (.mul "ch" "N"), terms := [("t", (.mul (.mul 2 "C2") "N"))] } }],
  .call ⟨Aut, Aut.tm⟩ [1, "N", "K", "W", (.pow2 "t"), 1] [{ buf := "sv", idx := { base := 0, terms := [] } }] [{ buf := "sw", idx := { base := 0, terms := [] } }],
  .copy { buf := "sw", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "one", idx := { base := 0, terms := [] } }, { buf := "sw", idx := { base := 0, terms := [] } }] [{ buf := "g2", idx := { base := 0, terms := [] } }],
  .call ⟨VecMat, VecMat.tm⟩ [2, "C2", "N", "K"] [{ buf := "sv", idx := { base := 0, terms := [] } }, { buf := "mpk", idx := { base := (.mul (.add "oH" "M4") "N"), terms := [("t", (.mul (.mul 2 "M4") "N"))] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
  .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "x1", idx := { base := 0, terms := [] } }, { buf := "g2", idx := { base := 0, terms := [] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x1", idx := { base := 0, terms := [] } }, { buf := "ct", idx := { base := (.mul (.add "ch" "C2") "N"), terms := [("t", (.mul (.mul 2 "C2") "N"))] } }] [{ buf := "ct", idx := { base := (.mul (.add "ch" "C2") "N"), terms := [("t", (.mul (.mul 2 "C2") "N"))] } }]]

/-- The body of the second loop (the digit encodings of `C_{g_t}`). -/
def encL2 : List Node := [
  .call ⟨Aut, Aut.tm⟩ [1, "N", "K", "W", (.pow2 "t"), 0] [{ buf := "sv", idx := { base := 0, terms := [] } }] [{ buf := "sw", idx := { base := 0, terms := [] } }],
  .copy { buf := "sw", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "mpk", idx := { base := (.mul (.add "oH" "M4") "N"), terms := [("t", (.mul (.mul 2 "M4") "N"))] } }] [{ buf := "Gc", idx := { base := 0, terms := [] } }],
  .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "ct", idx := { base := (.mul (.add "ch" "C2") "N"), terms := [("t", (.mul (.mul 2 "C2") "N"))] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
  .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "Gc", idx := { base := (.mul "C2" "N"), terms := [] } }, { buf := "x1", idx := { base := 0, terms := [] } }] [{ buf := "Gc", idx := { base := (.mul "C2" "N"), terms := [] } }],
  .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Gc", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
  .call ⟨VecMat, VecMat.tm⟩ [2, "CD", "N", "K"] [{ buf := "sw", idx := { base := 0, terms := [] } }, { buf := "mpk", idx := { base := (.mul "oAaut" "N"), terms := [("t", (.mul "AD" "N"))] } }] [{ buf := "big", idx := { base := 0, terms := [] } }],
  .call ⟨ScaleG, ScaleG.tm⟩ ["G4", "N", "K"] [{ buf := "VA", idx := { base := 0, terms := [] } }, { buf := "sw", idx := { base := 0, terms := [] } }] [{ buf := "big2", idx := { base := 0, terms := [] } }],
  .call ⟨RSub, RSub.tm⟩ ["CD", "N", "K"] [{ buf := "big", idx := { base := 0, terms := [] } }, { buf := "big2", idx := { base := 0, terms := [] } }] [{ buf := "big", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ ["CD", "N", "K"] [{ buf := "big", idx := { base := 0, terms := [] } }, { buf := "ct", idx := { base := (.mul "cca" "N"), terms := [("t", (.mul "CD" "N"))] } }] [{ buf := "ct", idx := { base := (.mul "cca" "N"), terms := [("t", (.mul "CD" "N"))] } }]]

/-- The body of the third loop (the attribute ciphertexts). -/
def encL3 : List Node := [
  .call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 8, "S"] [{ buf := "xb", idx := { base := 0, terms := [("t", 1)] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "r1", idx := { base := 0, terms := [] } }, { buf := "sv", idx := { base := 0, terms := [] } }] [{ buf := "g2", idx := { base := 0, terms := [] } }],
  .call ⟨VecMat, VecMat.tm⟩ [1, "C2", "N", "K"] [{ buf := "sv", idx := { base := 0, terms := [] } }, { buf := "mpk", idx := { base := (.mul "oa" "N"), terms := [("t", (.mul "C2" "N"))] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
  .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "g2", idx := { base := 0, terms := [] } }, { buf := "x1", idx := { base := 0, terms := [] } }] [{ buf := "g2", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "g2", idx := { base := 0, terms := [] } }, { buf := "ct", idx := { base := (.mul "ccb" "N"), terms := [("t", (.mul "C2" "N"))] } }] [{ buf := "ct", idx := { base := (.mul "ccb" "N"), terms := [("t", (.mul "C2" "N"))] } }],
  .copy { buf := "Cm", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "oa" "N"), terms := [("t", (.mul "C2" "N"))] } } (.mul "C2" "N"),
  .copy { buf := "Cm", idx := { base := (.mul "C2" "N"), terms := [] } } { buf := "ct", idx := { base := (.mul "ccb" "N"), terms := [("t", (.mul "C2" "N"))] } } (.mul "C2" "N"),
  .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Cm", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
  .call ⟨VecMat, VecMat.tm⟩ [2, "CD", "N", "K"] [{ buf := "sv", idx := { base := 0, terms := [] } }, { buf := "mpk", idx := { base := (.mul "oAin" "N"), terms := [("t", (.mul "AD" "N"))] } }] [{ buf := "big", idx := { base := 0, terms := [] } }],
  .call ⟨ScaleG, ScaleG.tm⟩ ["G4", "N", "K"] [{ buf := "VA", idx := { base := 0, terms := [] } }, { buf := "sv", idx := { base := 0, terms := [] } }] [{ buf := "big2", idx := { base := 0, terms := [] } }],
  .call ⟨RSub, RSub.tm⟩ ["CD", "N", "K"] [{ buf := "big", idx := { base := 0, terms := [] } }, { buf := "big2", idx := { base := 0, terms := [] } }] [{ buf := "big", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ ["CD", "N", "K"] [{ buf := "big", idx := { base := 0, terms := [] } }, { buf := "ct", idx := { base := (.mul "cci" "N"), terms := [("t", (.mul "CD" "N"))] } }] [{ buf := "ct", idx := { base := (.mul "cci" "N"), terms := [("t", (.mul "CD" "N"))] } }]]

/-- `c₀` and `c_m`. -/
def encTail : List Node := [
  .call ⟨VecMat, VecMat.tm⟩ [2, "C2", "N", "K"] [{ buf := "sv", idx := { base := 0, terms := [] } }, { buf := "mpk", idx := { base := (.mul "oA0" "N"), terms := [] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "one", idx := { base := 0, terms := [] } }, { buf := "sv", idx := { base := 0, terms := [] } }] [{ buf := "g2", idx := { base := 0, terms := [] } }],
  .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "x1", idx := { base := 0, terms := [] } }, { buf := "g2", idx := { base := 0, terms := [] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x1", idx := { base := 0, terms := [] } }, { buf := "ct", idx := { base := (.mul "cc0" "N"), terms := [] } }] [{ buf := "ct", idx := { base := (.mul "cc0" "N"), terms := [] } }],
  .call ⟨VecMat, VecMat.tm⟩ [2, 1, "N", "K"] [{ buf := "sv", idx := { base := 0, terms := [] } }, { buf := "mpk", idx := { base := (.mul "od" "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "r1", idx := { base := 0, terms := [] } }, { buf := "ct", idx := { base := (.mul "ccm" "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨EncBit, EncBit.tm⟩ ["N", "K"] [{ buf := "mu", idx := { base := 0, terms := [] } }] [{ buf := "acc", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "r1", idx := { base := 0, terms := [] } }, { buf := "acc", idx := { base := 0, terms := [] } }] [{ buf := "ct", idx := { base := (.mul "ccm" "N"), terms := [] } }]]

/-- The output. -/
def encEnd : List Node := [
  .call ⟨Unpack, Unpack.payloadTM⟩ [(.mul "Cc" "N"), "K"] [{ buf := "ct", idx := { base := 0, terms := [] } }] [{ buf := "wC", idx := { base := 0, terms := [] } }],
  .call ⟨Frame, Frame.payloadTM⟩ ["Lct"] [{ buf := "wC", idx := { base := 0, terms := [] } }] [{ buf := "eout", idx := { base := 0, terms := [] } }]]

/-- The body of `enc`. -/
def encBody : Node :=
  .seq (encHead ++ encSamp ++ encPre ++
    [.loop "t" "b" (.seq encL1), .loop "t" "b" (.seq encL2), .loop "t" .kappa (.seq encL3)] ++
    encTail ++ encEnd)

theorem algorithm?_enc (S : ℕ) : ∃ a, (explutCircuit S).algorithm? "enc" = some a ∧
    a.inputs = ["ein", "xlen"] ∧ a.outputs = ["eout"] ∧ (explutCircuit S).body a = encBody :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-! ### The sizes at `dims S κ` -/

section Env

variable (S κ : ℕ)

theorem envE_N : envG S κ "N" = (dims S κ).N := envD_N S κ
theorem envE_K : envG S κ "K" = (dims S κ).K := envD_K S κ
theorem envE_b : envG S κ "b" = (dims S κ).b := envD_b S κ
theorem envE_W : envG S κ "W" = 2 ^ (dims S κ).b := envD_W S κ
theorem envE_S : envG S κ "S" = S := env_S S κ
theorem envE_eta : envG S κ "eta" = Samplers.eta S κ := envD_eta S κ
theorem envE_fl : envG S κ "fl" = floodBits S κ := envD_fl S κ
theorem envE_C2 : envG S κ "C2" = C2 (dims S κ) := by rw [env_C2, envD_K]
theorem envE_M4 : envG S κ "M4" = M4 (dims S κ) := by rw [env_M4, envD_K]
theorem envE_G4 : envG S κ "G4" = G4 (dims S κ) := by rw [env_G4, envD_K]
theorem envE_CD : envG S κ "CD" = CD (dims S κ) := by rw [env_CD, envD_K]
theorem envE_AD : envG S κ "AD" = AD (dims S κ) := by rw [env_AD, envD_K]
theorem envE_J2 : envG S κ "J2" = J2 (dims S κ) := by rw [env_J2, envD_b]
theorem envE_BC : envG S κ "BC" = BC (dims S κ) := by rw [env_BC, envD_mb, envD_K, BC]
theorem envE_oH : envG S κ "oH" = oH (dims S κ) := by rw [env_oH, envE_BC]
theorem envE_oa : envG S κ "oa" = oa (dims S κ) := by rw [env_oa, envE_oH, envE_J2, envE_M4]
theorem envE_oA0 : envG S κ "oA0" = oA0 (dims S κ) κ := by rw [env_oA0, envE_oa, envE_C2]
theorem envE_oAin : envG S κ "oAin" = oAin (dims S κ) κ := by rw [env_oAin, envE_oA0, envE_M4]
theorem envE_oAaut : envG S κ "oAaut" = oAaut (dims S κ) κ := by
  rw [env_oAaut, envE_oAin, envE_AD]
theorem envE_od : envG S κ "od" = od (dims S κ) κ := by rw [env_od, envE_oAaut, envE_b, envE_AD]
theorem envE_P : envG S κ "P" = P (dims S κ) κ := by rw [env_P, envE_od]
theorem envE_ch : envG S κ "ch" = ch (dims S κ) := by rw [env_ch, envE_BC]
theorem envE_cca : envG S κ "cca" = cca (dims S κ) := by rw [env_cca, envE_ch, envE_J2, envE_C2]
theorem envE_ccb : envG S κ "ccb" = ccb (dims S κ) := by rw [env_ccb, envE_cca, envE_b, envE_CD]
theorem envE_cci : envG S κ "cci" = cci (dims S κ) κ := by rw [env_cci, envE_ccb, envE_C2]
theorem envE_cc0 : envG S κ "cc0" = cc0 (dims S κ) κ := by rw [env_cc0, envE_cci, envE_CD]
theorem envE_ccm : envG S κ "ccm" = ccm (dims S κ) κ := by rw [env_ccm, envE_cc0, envE_C2]
theorem envE_Cc : envG S κ "Cc" = Cc (dims S κ) κ := by rw [env_Cc, envE_ccm]
theorem envE_Lct : envG S κ "Lct" = Cc (dims S κ) κ * ((dims S κ).N * (dims S κ).K) := by
  rw [env_Lct, envE_Cc, env_RB, envE_N, envE_K]

/-- The loop variable. -/
theorem bv_t (env : String → ℕ) (k : ℕ) : bindVar env "t" k "t" = k := by simp [bindVar]

/-- The other sizes inside a loop. -/
theorem bv_ne (env : String → ℕ) (k : ℕ) {x : String} (h : x ≠ "t") :
    bindVar env "t" k x = env x := by simp [bindVar, h]

end Env

/-- Unfold the layout of the buffers. -/
macro "eunlay" : tactic => `(tactic| simp only [RB.len, P, od, oAaut, oAin, oA0, oa, oH, Cc, ccm,
  cc0, cci, ccb, cca, ch, BC, C2, M4, G4, CD, AD, J2] at *)

/-- The bounds of the layout that are linear in the products of sizes. -/
macro "elay" : tactic => `(tactic| ((try eunlay); omega))

/-! ### The stores of the computation -/

variable (D : Dims) (κ : ℕ)

/-- **The store `s` holds the key `mp`, `sv = (s, 1)`, `one = 1` and the ciphertext buffer `ct`**,
and agrees with `s0` outside the buffers of ring elements. -/
def Inv (s0 s : Store) (mp : ℕ → Rg D) (sx : Rg D) (ct : ℕ → Rg D) : Prop :=
  ∃ σ : RB → ℕ → Rg D, Rep D κ s σ ∧ σ .mpk = mp ∧ σ .sv = svF D sx ∧ σ .one = oneF D ∧
    σ .ct = ct ∧ ∀ x, (∀ b : RB, b.name ≠ x) → s.lookup x = s0.lookup x

/-! ### The statements of the parts -/

section Stmts

variable (m : Type → Type) [Monad m] [Alternative m] (S : ℕ) (H : Handler m)

/-- `b = s B + e_b`. -/
def PreStmt : Prop :=
  ∀ (s0 s : Store) (mp : ℕ → Rg (dims S κ)) (sx : Rg (dims S κ)) (ct : ℕ → Rg (dims S κ)),
    Inv (dims S κ) κ s0 s mp sx ct →
    ∃ s', (Node.runAll (explutCircuit S) κ H encPre (envG S κ) s : m Store) = pure s' ∧
      Inv (dims S κ) κ s0 s' mp sx (ctB (dims S κ) mp sx ct)

/-- The first loop. -/
def Loop1Stmt : Prop :=
  ∀ (s0 s : Store) (mp : ℕ → Rg (dims S κ)) (sx : Rg (dims S κ)) (ct : ℕ → Rg (dims S κ)),
    Inv (dims S κ) κ s0 s mp sx ct →
    ∃ s', (Node.run (explutCircuit S) κ H (.loop "t" "b" (.seq encL1)) (envG S κ) s : m Store) =
        pure s' ∧
      Inv (dims S κ) κ s0 s' mp sx
        ((List.range (dims S κ).b).foldl (fun ct t => step1 (dims S κ) mp sx t ct) ct)

/-- The second loop. -/
def Loop2Stmt : Prop :=
  ∀ (s0 s : Store) (mp : ℕ → Rg (dims S κ)) (sx : Rg (dims S κ)) (ct : ℕ → Rg (dims S κ)),
    Inv (dims S κ) κ s0 s mp sx ct →
    ∃ s', (Node.run (explutCircuit S) κ H (.loop "t" "b" (.seq encL2)) (envG S κ) s : m Store) =
        pure s' ∧
      Inv (dims S κ) κ s0 s' mp sx
        ((List.range (dims S κ).b).foldl (fun ct t => step2 (dims S κ) κ mp sx t ct) ct)

/-- The third loop, with the attribute bytes `xv t` in the buffer `xb`. -/
def Loop3Stmt : Prop :=
  ∀ (s0 s : Store) (mp : ℕ → Rg (dims S κ)) (sx : Rg (dims S κ)) (ct : ℕ → Rg (dims S κ))
    (XB : Array ℕ) (xv : ℕ → ℕ),
    s0.lookup "xb" = some XB → (∀ t < κ, (XB.toList.drop t).take 1 = [xv t]) →
    (∀ t < κ, xv t < 2 ^ 8) →
    Inv (dims S κ) κ s0 s mp sx ct →
    ∃ s', (Node.run (explutCircuit S) κ H (.loop "t" .kappa (.seq encL3)) (envG S κ) s : m Store) =
        pure s' ∧
      Inv (dims S κ) κ s0 s' mp sx
        ((List.range κ).foldl (fun ct t => step3 (dims S κ) κ S mp xv sx t ct) ct)

/-- `c₀` and `c_m`, with the message bit in the buffer `mu`. -/
def TailStmt : Prop :=
  ∀ (s0 s : Store) (mp : ℕ → Rg (dims S κ)) (sx : Rg (dims S κ)) (ct : ℕ → Rg (dims S κ))
    (μ : Bool),
    s0.lookup "mu" = some #[if μ then 1 else 0] →
    Inv (dims S κ) κ s0 s mp sx ct →
    ∃ s', (Node.runAll (explutCircuit S) κ H encTail (envG S κ) s : m Store) = pure s' ∧
      Inv (dims S κ) κ s0 s' mp sx (tail (dims S κ) κ mp μ sx ct)

/-- The output: the framed word of the ciphertext buffer. -/
def EndStmt : Prop :=
  ∀ (s0 s : Store) (mp : ℕ → Rg (dims S κ)) (sx : Rg (dims S κ)) (ct : ℕ → Rg (dims S κ)),
    s0.lookup "wC" = some (Array.replicate (envG S κ "Lct") 0) →
    s0.lookup "eout" = some (Array.replicate (2 * envG S κ "Lct" + 1) 0) →
    Inv (dims S κ) κ s0 s mp sx ct →
    (Node.runAll (explutCircuit S) κ H encEnd (envG S κ) s >>= fun s' =>
        ["eout"].mapM (Store.get s') : m (List (Array ℕ))) =
      pure [(bitsToNats (frameBits
        (ringsWord (dims S κ) ((List.range (Cc (dims S κ) κ)).map ct)))).toArray]

/-- The input word of `enc`. -/
noncomputable def encIn (S κ : ℕ) (mpk : MPKt (dims S κ) κ) (x : Growing.Attribute κ) (μ : Bool) : List Bool :=
  encodeTuple [given κ, mpkWord (dims S κ) mpk, Growing.encAttribute κ x, [μ]]

/-- The store at the start of `enc` on the word `w`. -/
noncomputable def encInit (S κ : ℕ) (w : List Bool) : Store :=
  (explutCircuit S).initStore κ ["ein", "xlen"]
    [(chunks (envG S κ "Ein") 1 w).toArray, #[min w.length (envG S κ "Ein" * 1) % 2 ^ envG S κ "Wl"]]

/-- The attribute bytes. -/
def attrV (x : Growing.Attribute κ) : ℕ → ℕ := fun t => if h : t < κ then (x ⟨t, h⟩).val else 0

/-- The parsing of the input: the key in `mpk`, `one = 1`, the other buffers of ring elements zero;
the attribute bytes in `xb`, the message bit in `mu`, and the output buffers still zero. -/
def HeadStmt : Prop :=
  ∀ (mpk : MPKt (dims S κ) κ) (x : Growing.Attribute κ) (μ : Bool),
    ∃ s1, (Node.runAll (explutCircuit S) κ H encHead (envG S κ)
        (encInit S κ (encIn S κ mpk x μ)) : m Store) = pure s1 ∧
      Rep (dims S κ) κ s1 (Function.update (Function.update (fun _ _ => 0) .mpk
        (fun r => (mpkList mpk).getD r 0)) .one (oneF (dims S κ))) ∧
      (∃ XB, s1.lookup "xb" = some XB ∧ ∀ t < κ, (XB.toList.drop t).take 1 = [attrV κ x t]) ∧
      s1.lookup "mu" = some #[if μ then 1 else 0] ∧
      s1.lookup "wC" = some (Array.replicate (envG S κ "Lct") 0) ∧
      s1.lookup "eout" = some (Array.replicate (2 * envG S κ "Lct" + 1) 0)

/-- **The samplers**: the run of `encSamp`, followed by any `k`, draws the coins of the eight
samplers in order and continues with a store that holds `sv = (s, 1)` and the samples `ct0` in
`ct`, and keeps the key, `one` and the buffers that are not of ring elements. -/
def SampStmt : Prop :=
  ∀ (s1 : Store) (σ : RB → ℕ → Rg (dims S κ)), Rep (dims S κ) κ s1 σ → σ .one = oneF (dims S κ) →
    ∃ F : List Bool → List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
        List Bool → Store,
      (∀ c0 c1 c2 c3 c4 c5 c6 c7, ∃ σ' : RB → ℕ → Rg (dims S κ),
        Rep (dims S κ) κ (F c0 c1 c2 c3 c4 c5 c6 c7) σ' ∧ σ' .mpk = σ .mpk ∧
        σ' .one = oneF (dims S κ) ∧
        (∀ r < 2, σ' .sv r = svF (dims S κ) (Samplers.cbdRing (dims S κ) (Samplers.eta S κ)
          (Samplers.block ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ)) c0 0)) r) ∧
        (∀ r < Cc (dims S κ) κ, σ' .ct r = ct0 (dims S κ) κ
          (blocksOf (dims S κ) (BC (dims S κ)) (Samplers.eta S κ + Samplers.eta S κ)
            (Samplers.cbdRing (dims S κ) (Samplers.eta S κ)) c1)
          (blocksOf (dims S κ) (J2 (dims S κ) * C2 (dims S κ))
            (Samplers.eta S κ + Samplers.eta S κ) (Samplers.cbdRing (dims S κ) (Samplers.eta S κ)) c2)
          (blocksOf (dims S κ) ((dims S κ).b * CD (dims S κ)) (floodBits S κ)
            (Samplers.floodRingOf (dims S κ) (floodBits S κ)) c3)
          (blocksOf (dims S κ) (κ * C2 (dims S κ)) (floodBits S κ)
            (Samplers.floodRingOf (dims S κ) (floodBits S κ)) c4)
          (blocksOf (dims S κ) (κ * CD (dims S κ)) (floodBits S κ)
            (Samplers.floodRingOf (dims S κ) (floodBits S κ)) c5)
          (blocksOf (dims S κ) (C2 (dims S κ)) (floodBits S κ)
            (Samplers.floodRingOf (dims S κ) (floodBits S κ)) c6)
          (Samplers.cbdRing (dims S κ) (Samplers.eta S κ)
            (Samplers.block ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ)) c7 0)) r) ∧
        ∀ x, (∀ b : RB, b.name ≠ x) → (F c0 c1 c2 c3 c4 c5 c6 c7).lookup x = s1.lookup x) ∧
      ∀ (α : Type) (k : Store → m α),
        ((Node.runAll (explutCircuit S) κ H encSamp (envG S κ) s1 : m Store) >>= k) =
          H.coins (1 * ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ))) >>= fun c0 =>
          H.coins (BC (dims S κ) * ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ))) >>= fun c1 =>
          H.coins (J2 (dims S κ) * C2 (dims S κ) *
            ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ))) >>= fun c2 =>
          H.coins ((dims S κ).b * CD (dims S κ) * ((dims S κ).N * floodBits S κ)) >>= fun c3 =>
          H.coins (κ * C2 (dims S κ) * ((dims S κ).N * floodBits S κ)) >>= fun c4 =>
          H.coins (κ * CD (dims S κ) * ((dims S κ).N * floodBits S κ)) >>= fun c5 =>
          H.coins (C2 (dims S κ) * ((dims S κ).N * floodBits S κ)) >>= fun c6 =>
          H.coins (1 * ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ))) >>= fun c7 =>
            k (F c0 c1 c2 c3 c4 c5 c6 c7)

end Stmts

end AdvancedCryptography.ExpLUT.Arch.EncRun
