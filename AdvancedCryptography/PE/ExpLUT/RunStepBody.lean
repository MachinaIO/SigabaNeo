import PE.ExpLUT.RunStepSafe

/-!
# The bodies of `dec` and `keyGen`

The algorithms `dec` and `keyGen` of `explutCircuit S` with their subcircuits expanded, cut into three
parts each: the parsing of the input (`decHead`, `keyHead`, ending with the validity bit `vok`),
the computation (`decMid`, `keyMid`), and the masking of the output by `vok` (`decEnd`, `keyEnd`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit

/-- The parsing of the input of `dec`. -/
def decHead : List Node := [
  .call ⟨Field, Field.tm⟩ ["Din", "Wl", 4, 1, "Lsk", 1] [{ buf := "din", idx := { base := 0, terms := [] } }, { buf := "dlen", idx := { base := 0, terms := [] } }] [{ buf := "wS", idx := { base := 0, terms := [] } }, { buf := "flen", idx := { base := 0, terms := [] } }, { buf := "fok", idx := { base := 0, terms := [] } }],
  .call ⟨Pack, Pack.tm⟩ [(.mul "P" "N"), "K"] [{ buf := "wS", idx := { base := 0, terms := [] } }] [{ buf := "mpk", idx := { base := 0, terms := [] } }],
  .call ⟨Pack, Pack.tm⟩ [(.mul "KC" "N"), "K"] [{ buf := "wS", idx := { base := "Lmpk", terms := [] } }] [{ buf := "key", idx := { base := 0, terms := [] } }],
  .call ⟨Field, Field.tm⟩ ["Din", "Wl", 4, 2, "Lt", 0] [{ buf := "din", idx := { base := 0, terms := [] } }, { buf := "dlen", idx := { base := 0, terms := [] } }] [{ buf := "wT", idx := { base := 0, terms := [] } }, { buf := "flen", idx := { base := 0, terms := [] } }, { buf := "tok", idx := { base := 0, terms := [] } }],
  .call ⟨TableParse, TableParse.tm⟩ ["S", "b", .kappa, "Lt", "Wl"] [{ buf := "wT", idx := { base := 0, terms := [] } }, { buf := "flen", idx := { base := 0, terms := [] } }] [{ buf := "vok", idx := { base := 0, terms := [] } }, { buf := "tab", idx := { base := 0, terms := [] } }, { buf := "mode", idx := { base := 0, terms := [] } }],
  .select { buf := "vok", idx := { base := 0, terms := [] } } { buf := "fok", idx := { base := 0, terms := [] } } { buf := "vok", idx := { base := 0, terms := [] } } { buf := "fok", idx := { base := 0, terms := [] } },
  .select { buf := "vok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } } { buf := "vok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } },
  .call ⟨Field, Field.tm⟩ ["Din", "Wl", 4, 3, "Lct", 1] [{ buf := "din", idx := { base := 0, terms := [] } }, { buf := "dlen", idx := { base := 0, terms := [] } }] [{ buf := "wC", idx := { base := 0, terms := [] } }, { buf := "flen", idx := { base := 0, terms := [] } }, { buf := "tok", idx := { base := 0, terms := [] } }],
  .select { buf := "vok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } } { buf := "vok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } }]

/-- The computation of `dec`, up to the decoded bit `mu`. -/
noncomputable def decMid : List Node := [
  .call ⟨Pack, Pack.tm⟩ [(.mul "Cc" "N"), "K"] [{ buf := "wC", idx := { base := 0, terms := [] } }] [{ buf := "ct", idx := { base := 0, terms := [] } }],
  .call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 1, 0] [{ buf := "zbit", idx := { base := 0, terms := [] } }] [{ buf := "one", idx := { base := 0, terms := [] } }],
  .copy { buf := "e10", idx := { base := 0, terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .copy { buf := "e01", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "one", idx := { base := 0, terms := [] } }, { buf := "e01", idx := { base := 0, terms := [] } }] [{ buf := "g1", idx := { base := 0, terms := [] } }],
  .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "oA0" "N"), terms := [] } } (.mul "M4" "N"),
  .copy { buf := "ccur", idx := { base := 0, terms := [] } } { buf := "ct", idx := { base := (.mul "cc0" "N"), terms := [] } } (.mul "C2" "N"),
  .loop "i" .kappa (
    .seq [
      .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
      .call ⟨MatMulT, MatMulT.tm⟩ ["M4", "G4", 1, "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oAin" (.mul "i" "AD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "Ar", idx := { base := 0, terms := [] } }],
      .copy { buf := "Cm", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul (.add "oa" (.mul "i" "C2")) "N"), terms := [] } } (.mul "C2" "N"),
      .copy { buf := "Cm", idx := { base := (.mul "C2" "N"), terms := [] } } { buf := "ct", idx := { base := (.mul (.add "ccb" (.mul "i" "C2")) "N"), terms := [] } } (.mul "C2" "N"),
      .call ⟨MatMulT, MatMulT.tm⟩ ["C2", "G4", 1, "N", "K"] [{ buf := "ct", idx := { base := (.mul (.add "cci" (.mul "i" "CD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "x2", idx := { base := 0, terms := [] } }],
      .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Cm", idx := { base := 0, terms := [] } }] [{ buf := "VC", idx := { base := 0, terms := [] } }],
      .call ⟨MatMulT, MatMulT.tm⟩ ["C2", "C2", 1, "N", "K"] [{ buf := "VC", idx := { base := 0, terms := [] } }, { buf := "ccur", idx := { base := 0, terms := [] } }] [{ buf := "x3", idx := { base := 0, terms := [] } }],
      .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x2", idx := { base := 0, terms := [] } }, { buf := "x3", idx := { base := 0, terms := [] } }] [{ buf := "cr", idx := { base := 0, terms := [] } }],
      .call ⟨LutCoefs, LutCoefs.tm⟩ ["N", "K", "b", "b"] [{ buf := "tab", idx := { base := (.mul "i" "W"), terms := [] } }, { buf := "mode", idx := { base := "i", terms := [] } }] [{ buf := "coef", idx := { base := 0, terms := [] } }],
      .loop "t" "b" (
        .loop "j" (.pow2 "t") (
          .seq [
            .seq [
              .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }] [{ buf := "Ak", idx := { base := 0, terms := [] } }],
              .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Ak", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
              .call ⟨MatMulT, MatMulT.tm⟩ ["M4", "G4", 1, "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oAaut" (.mul "t" "AD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "Mid", idx := { base := 0, terms := [] } }],
              .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Mid", idx := { base := 0, terms := [] } }] [{ buf := "VM", idx := { base := 0, terms := [] } }],
              .call ⟨MatMulT, MatMulT.tm⟩ [2, "C2", "C2", "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oH" (.mul (.mul 2 "t") "M4")) "N"), terms := [] } }, { buf := "VM", idx := { base := 0, terms := [] } }] [{ buf := "Ar", idx := { base := (.mul (.mul (.add (.pow2 "t") "j") "M4") "N"), terms := [] } }]],
            .seq [
              .call ⟨MatMulT, MatMulT.tm⟩ ["C2", "C2", 1, "N", "K"] [{ buf := "VM", idx := { base := 0, terms := [] } }, { buf := "ct", idx := { base := (.mul (.add "ch" (.mul (.mul 2 "t") "C2")) "N"), terms := [] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
              .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "mpk", idx := { base := (.mul (.add "oH" (.mul (.add (.mul 2 "t") 1) "M4")) "N"), terms := [] } }] [{ buf := "Gc", idx := { base := 0, terms := [] } }],
              .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "ct", idx := { base := (.mul (.add "ch" (.mul (.add (.mul 2 "t") 1) "C2")) "N"), terms := [] } }] [{ buf := "g2", idx := { base := 0, terms := [] } }],
              .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "Gc", idx := { base := (.mul "C2" "N"), terms := [] } }, { buf := "g2", idx := { base := 0, terms := [] } }] [{ buf := "Gc", idx := { base := (.mul "C2" "N"), terms := [] } }],
              .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "cr", idx := { base := (.mul (.mul "j" "C2") "N"), terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
              .call ⟨MatMulT, MatMulT.tm⟩ ["C2", "G4", 1, "N", "K"] [{ buf := "ct", idx := { base := (.mul (.add "cca" (.mul "t" "CD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "x2", idx := { base := 0, terms := [] } }],
              .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Gc", idx := { base := 0, terms := [] } }] [{ buf := "VC", idx := { base := 0, terms := [] } }],
              .call ⟨MatMulT, MatMulT.tm⟩ ["C2", "C2", 1, "N", "K"] [{ buf := "VC", idx := { base := 0, terms := [] } }, { buf := "ck", idx := { base := 0, terms := [] } }] [{ buf := "x3", idx := { base := 0, terms := [] } }],
              .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x2", idx := { base := 0, terms := [] } }, { buf := "x3", idx := { base := 0, terms := [] } }] [{ buf := "x2", idx := { base := 0, terms := [] } }],
              .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x1", idx := { base := 0, terms := [] } }, { buf := "x2", idx := { base := 0, terms := [] } }] [{ buf := "cr", idx := { base := (.mul (.mul (.add (.pow2 "t") "j") "C2") "N"), terms := [] } }]]])),
      .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "M4" "N"),
      .copy { buf := "ccur", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "C2" "N"),
      .loop "j" "W" (
        .seq [
          .seq [
            .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := 0, terms := [] } }],
            .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e01", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := (.mul "C2" "N"), terms := [] } }],
            .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "aG", idx := { base := 0, terms := [] } }] [{ buf := "VG", idx := { base := 0, terms := [] } }],
            .call ⟨MatMulT, MatMulT.tm⟩ [2, "C2", "C2", "N", "K"] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }, { buf := "VG", idx := { base := 0, terms := [] } }] [{ buf := "tA", idx := { base := 0, terms := [] } }],
            .call ⟨RAdd, RAdd.tm⟩ ["M4", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "tA", idx := { base := 0, terms := [] } }] [{ buf := "Acur", idx := { base := 0, terms := [] } }]],
          .seq [
            .call ⟨MatMulT, MatMulT.tm⟩ ["C2", "C2", 1, "N", "K"] [{ buf := "VG", idx := { base := 0, terms := [] } }, { buf := "cr", idx := { base := (.mul (.mul "j" "C2") "N"), terms := [] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
            .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "ccur", idx := { base := 0, terms := [] } }, { buf := "x1", idx := { base := 0, terms := [] } }] [{ buf := "ccur", idx := { base := 0, terms := [] } }]]])]),
  .loop "i" "W" (
    .seq [
      .call ⟨RSub, RSub.tm⟩ ["BC", "N", "K"] [{ buf := "ct", idx := { base := 0, terms := [] } }, { buf := "mpk", idx := { base := (.mul "BC" "N"), terms := [] } }] [{ buf := "sB", idx := { base := 0, terms := [] } }],
      .call ⟨Aut, Aut.tm⟩ ["BC", "N", "K", "W", "i", 0] [{ buf := "sB", idx := { base := 0, terms := [] } }] [{ buf := "sB", idx := { base := 0, terms := [] } }],
      .call ⟨VecMat, VecMat.tm⟩ ["BC", 1, "N", "K"] [{ buf := "sB", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
      .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "acc", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "acc", idx := { base := 0, terms := [] } }],
      .loop "k" "J2" (
        .seq [
          .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "ct", idx := { base := (.mul "ch" "N"), terms := [("k", (.mul "C2" "N"))] } }, { buf := "mpk", idx := { base := (.mul (.add "oH" "C2") "N"), terms := [("k", (.mul "M4" "N"))] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", "i", 0] [{ buf := "ck", idx := { base := 0, terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "g1", idx := { base := 0, terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kE" "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("k", (.mul "C2" "N"))] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "acc", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "acc", idx := { base := 0, terms := [] } }]])]),
  .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "ccur", idx := { base := 0, terms := [] } }, { buf := "Acur", idx := { base := (.mul "C2" "N"), terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
  .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kL" "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "acc", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "acc", idx := { base := 0, terms := [] } }],
  .call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [{ buf := "ct", idx := { base := (.mul "ccm" "N"), terms := [] } }, { buf := "mpk", idx := { base := (.mul (.add "od" 1) "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [{ buf := "r1", idx := { base := 0, terms := [] } }, { buf := "acc", idx := { base := 0, terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨Decode, Decode.tm⟩ ["N", "K"] [{ buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "mu", idx := { base := 0, terms := [] } }]]

/-- The masking and framing of the bit of `dec`. -/
noncomputable def decEnd : List Node := [
  .call ⟨Mask, Mask.tm⟩ [1, 1] [{ buf := "vok", idx := { base := 0, terms := [] } }, { buf := "mu", idx := { base := 0, terms := [] } }] [{ buf := "mu", idx := { base := 0, terms := [] } }],
  .call ⟨Frame, Frame.tm⟩ [1] [{ buf := "mu", idx := { base := 0, terms := [] } }] [{ buf := "dout", idx := { base := 0, terms := [] } }]]

/-- The parsing of the input of `keyGen`. -/
def keyHead : List Node := [
  .call ⟨Field, Field.tm⟩ ["Kin", "Wl", 3, 1, "Lmsk", 1] [{ buf := "kin", idx := { base := 0, terms := [] } }, { buf := "klen", idx := { base := 0, terms := [] } }] [{ buf := "wM", idx := { base := 0, terms := [] } }, { buf := "flen", idx := { base := 0, terms := [] } }, { buf := "fok", idx := { base := 0, terms := [] } }],
  .call ⟨Pack, Pack.tm⟩ [(.mul "P" "N"), "K"] [{ buf := "wM", idx := { base := 0, terms := [] } }] [{ buf := "mpk", idx := { base := 0, terms := [] } }],
  .call ⟨Pack, Pack.tm⟩ [(.mul "Tn" "N"), "K"] [{ buf := "wM", idx := { base := "Lmpk", terms := [] } }] [{ buf := "tr", idx := { base := 0, terms := [] } }],
  .call ⟨Field, Field.tm⟩ ["Kin", "Wl", 3, 2, "Lt", 0] [{ buf := "kin", idx := { base := 0, terms := [] } }, { buf := "klen", idx := { base := 0, terms := [] } }] [{ buf := "wT", idx := { base := 0, terms := [] } }, { buf := "flen", idx := { base := 0, terms := [] } }, { buf := "tok", idx := { base := 0, terms := [] } }],
  .call ⟨TableParse, TableParse.tm⟩ ["S", "b", .kappa, "Lt", "Wl"] [{ buf := "wT", idx := { base := 0, terms := [] } }, { buf := "flen", idx := { base := 0, terms := [] } }] [{ buf := "vok", idx := { base := 0, terms := [] } }, { buf := "tab", idx := { base := 0, terms := [] } }, { buf := "mode", idx := { base := 0, terms := [] } }],
  .select { buf := "vok", idx := { base := 0, terms := [] } } { buf := "fok", idx := { base := 0, terms := [] } } { buf := "vok", idx := { base := 0, terms := [] } } { buf := "fok", idx := { base := 0, terms := [] } },
  .select { buf := "vok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } } { buf := "vok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } }]

/-- The computation of `keyGen`, up to the framed key `kout`. -/
noncomputable def keyMid : List Node := [
  .call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 1, 0] [{ buf := "zbit", idx := { base := 0, terms := [] } }] [{ buf := "one", idx := { base := 0, terms := [] } }],
  .copy { buf := "e10", idx := { base := 0, terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .copy { buf := "e01", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "one", idx := { base := 0, terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "g0", idx := { base := 0, terms := [] } }],
  .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "oA0" "N"), terms := [] } } (.mul "M4" "N"),
  .loop "i" .kappa (
    .seq [
      .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
      .call ⟨MatMulT, MatMulT.tm⟩ ["M4", "G4", 1, "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oAin" (.mul "i" "AD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "Ar", idx := { base := 0, terms := [] } }],
      .call ⟨LutCoefs, LutCoefs.tm⟩ ["N", "K", "b", "b"] [{ buf := "tab", idx := { base := (.mul "i" "W"), terms := [] } }, { buf := "mode", idx := { base := "i", terms := [] } }] [{ buf := "coef", idx := { base := 0, terms := [] } }],
      .loop "t" "b" (
        .loop "j" (.pow2 "t") (
          .seq [
            .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }] [{ buf := "Ak", idx := { base := 0, terms := [] } }],
            .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Ak", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
            .call ⟨MatMulT, MatMulT.tm⟩ ["M4", "G4", 1, "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oAaut" (.mul "t" "AD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "Mid", idx := { base := 0, terms := [] } }],
            .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Mid", idx := { base := 0, terms := [] } }] [{ buf := "VM", idx := { base := 0, terms := [] } }],
            .call ⟨MatMulT, MatMulT.tm⟩ [2, "C2", "C2", "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oH" (.mul (.mul 2 "t") "M4")) "N"), terms := [] } }, { buf := "VM", idx := { base := 0, terms := [] } }] [{ buf := "Ar", idx := { base := (.mul (.mul (.add (.pow2 "t") "j") "M4") "N"), terms := [] } }]])),
      .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "M4" "N"),
      .loop "j" "W" (
        .seq [
          .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := 0, terms := [] } }],
          .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e01", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := (.mul "C2" "N"), terms := [] } }],
          .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "aG", idx := { base := 0, terms := [] } }] [{ buf := "VG", idx := { base := 0, terms := [] } }],
          .call ⟨MatMulT, MatMulT.tm⟩ [2, "C2", "C2", "N", "K"] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }, { buf := "VG", idx := { base := 0, terms := [] } }] [{ buf := "tA", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ ["M4", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "tA", idx := { base := 0, terms := [] } }] [{ buf := "Acur", idx := { base := 0, terms := [] } }]])]),
  .loop "i" "W" (
    .call ⟨SampleBox, SampleBox.tm⟩ ["mb", "N", "K", "bxB"] [] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }]),
  .call ⟨SampleBox, SampleBox.tm⟩ [(.add (.mul (.mul "W" "J2") "C2") "C2"), "N", "K", "bxB"] [] [{ buf := "key", idx := { base := (.mul "kE" "N"), terms := [] } }],
  .loop "i" "W" (
    .seq [
      .call ⟨Aut, Aut.tm⟩ ["mb", "N", "K", "W", "i", 0] [{ buf := "mpk", idx := { base := 0, terms := [] } }] [{ buf := "sB", idx := { base := 0, terms := [] } }],
      .call ⟨VecMat, VecMat.tm⟩ ["mb", 1, "N", "K"] [{ buf := "sB", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }],
      .loop "k" "J2" (
        .seq [
          .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", "i", 0] [{ buf := "mpk", idx := { base := (.mul "oH" "N"), terms := [("k", (.mul "M4" "N"))] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kE" "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("k", (.mul "C2" "N"))] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }]])]),
  .loop "t" "b" (
    .seq [
      .loop "i" "W" (
        .call ⟨MatMulT, MatMulT.tm⟩ [1, "C2", 1, "N", "K"] [{ buf := "g0", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kE" "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("t", (.mul (.mul 2 "C2") "N"))] } }] [{ buf := "gk", idx := { base := 0, terms := [("i", "N")] } }]),
      .call ⟨RotBlocks, RotBlocks.tm⟩ ["W", "N", "K", (.pow2 "t"), 0] [{ buf := "gk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }],
      .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }],
      .loop "i" "W" (
        .call ⟨MatMulT, MatMulT.tm⟩ [1, "C2", 1, "N", "K"] [{ buf := "g0", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul (.add "kE" "C2") "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("t", (.mul (.mul 2 "C2") "N"))] } }] [{ buf := "gk", idx := { base := 0, terms := [("i", "N")] } }]),
      .call ⟨RotBlocks, RotBlocks.tm⟩ ["W", "N", "K", (.pow2 "t"), 1] [{ buf := "gk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }],
      .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }]]),
  .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kL" "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }],
  .copy { buf := "tg", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "W" "N"),
  .copy { buf := "tg", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "od" "N"), terms := [] } } "N",
  .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "tg", idx := { base := 0, terms := [] } }, { buf := "yk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }],
  .call ⟨GDec, GDec.tm⟩ ["W", "N", "K"] [{ buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "zk", idx := { base := 0, terms := [] } }],
  .loop "i" "W" (
    .seq [
      .copy { buf := "key", idx := { base := (.mul "mb" "N"), terms := [("i", (.mul "BC" "N"))] } } { buf := "zk", idx := { base := 0, terms := [("i", (.mul "K" "N"))] } } (.mul "K" "N"),
      .call ⟨Aut, Aut.tm⟩ ["Tn", "N", "K", "W", "i", 0] [{ buf := "tr", idx := { base := 0, terms := [] } }] [{ buf := "sT", idx := { base := 0, terms := [] } }],
      .call ⟨MatMulT, MatMulT.tm⟩ ["mb", "K", 1, "N", "K"] [{ buf := "sT", idx := { base := 0, terms := [] } }, { buf := "zk", idx := { base := 0, terms := [("i", (.mul "K" "N"))] } }] [{ buf := "sB", idx := { base := 0, terms := [] } }],
      .call ⟨RAdd, RAdd.tm⟩ ["mb", "N", "K"] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }, { buf := "sB", idx := { base := 0, terms := [] } }] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }]]),
  .call ⟨InBox, InBox.tm⟩ [(.add (.mul (.mul "W" "J2") "C2") "C2"), "N", "K", "bxB", "shB"] [{ buf := "key", idx := { base := (.mul "kE" "N"), terms := [] } }] [{ buf := "bok", idx := { base := 0, terms := [] } }],
  .loop "i" "W" (
    .seq [
      .call ⟨InBox, InBox.tm⟩ ["mb", "N", "K", "bxB", "shB"] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }] [{ buf := "tok", idx := { base := 0, terms := [] } }],
      .select { buf := "bok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } } { buf := "bok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } }]),
  .call ⟨Mask, Mask.tm⟩ [(.mul "KC" "N"), "K"] [{ buf := "bok", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := 0, terms := [] } }] [{ buf := "key", idx := { base := 0, terms := [] } }],
  .call ⟨Unpack, Unpack.tm⟩ [(.mul "P" "N"), "K"] [{ buf := "mpk", idx := { base := 0, terms := [] } }] [{ buf := "wS", idx := { base := 0, terms := [] } }],
  .call ⟨Unpack, Unpack.tm⟩ [(.mul "KC" "N"), "K"] [{ buf := "key", idx := { base := 0, terms := [] } }] [{ buf := "wS", idx := { base := "Lmpk", terms := [] } }],
  .call ⟨Frame, Frame.tm⟩ ["Lsk"] [{ buf := "wS", idx := { base := 0, terms := [] } }] [{ buf := "kout", idx := { base := 0, terms := [] } }]]

/-- The masking of the output of `keyGen`. -/
noncomputable def keyEnd : List Node := [
  .call ⟨Mask, Mask.tm⟩ [(.add (.mul 2 "Lsk") 1), 1] [{ buf := "vok", idx := { base := 0, terms := [] } }, { buf := "kout", idx := { base := 0, terms := [] } }] [{ buf := "kout", idx := { base := 0, terms := [] } }],
  .call ⟨Const, Const.tm⟩ ["Wl", (.add (.mul 2 "Lsk") 1)] [] [{ buf := "klo", idx := { base := 0, terms := [] } }],
  .call ⟨Const, Const.tm⟩ ["Wl", 1] [] [{ buf := "flen", idx := { base := 0, terms := [] } }],
  .select { buf := "klo", idx := { base := 0, terms := [] } } { buf := "vok", idx := { base := 0, terms := [] } } { buf := "klo", idx := { base := 0, terms := [] } } { buf := "flen", idx := { base := 0, terms := [] } }]

variable (S : ℕ)

theorem algorithm?_dec : ∃ a, (explutCircuit S).algorithm? "dec" = some a ∧ a.inputs = ["din", "dlen"] ∧
    a.outputs = ["dout"] ∧ (explutCircuit S).body a = .seq (decHead ++ decMid ++ decEnd) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem algorithm?_keyGen : ∃ a, (explutCircuit S).algorithm? "keyGen" = some a ∧
    a.inputs = ["kin", "klen"] ∧ a.outputs = ["kout", "klo"] ∧
    (explutCircuit S).body a = .seq (keyHead ++ keyMid ++ keyEnd) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

end AdvancedCryptography.ExpLUT.Arch
