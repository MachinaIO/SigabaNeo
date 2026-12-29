import PE.ExpLUT.ReductionOracleKeyChSafe

/-!
# The key channel: the body of the own algorithm `key`

`ownNode C "key"` written out (`ownNode_key`, by `rfl`), cut into the head (`keyHead C`: the
parsing of the predicate word, its run on the attribute and the validity bit `vok`), the middle
(`keyMid C`: one try of box rejection with the simulated trapdoor and the answer word) and the end
(`keyEnd C`: the length of the answer, `Kn` or `zw` by `vok`); and the buffers of `oimp C` the body
touches (`ob_*`, by `rfl`).
-/

set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit Arch

variable (C : Consts)

/-- The head of `key`: `TableParse`, `BPRun` and the two selections of `vok`. -/
def keyHead : List Node := [
  .call ⟨Arch.TableParse, Arch.TableParse.tm⟩ [(.const (C.oenv "S")), (.const (C.oenv "b")), (.const (C.oenv "kk")), (.const (C.oenv "L")), (.const (C.oenv "Wq"))] [⟨"r.q", ⟨(.const 0), []⟩⟩, ⟨"r.ql", ⟨(.const 0), []⟩⟩] [⟨"r.vok", ⟨(.const 0), []⟩⟩, ⟨"r.tab", ⟨(.const 0), []⟩⟩, ⟨"r.mode", ⟨(.const 0), []⟩⟩],
  .call ⟨BPRun, BPRun.tm⟩ [(.const (C.oenv "S")), (.const (C.oenv "b")), (.const (C.oenv "kk")), (.const (C.oenv "kk"))] [⟨"r.tab", ⟨(.const 0), []⟩⟩, ⟨"r.xb", ⟨(.const 0), []⟩⟩] [⟨"r.zst", ⟨(.const 0), []⟩⟩, ⟨"r.ust", ⟨(.const 0), []⟩⟩, ⟨"r.out", ⟨(.const 0), []⟩⟩],
  .select ⟨"r.vok", ⟨(.const 0), []⟩⟩ ⟨"r.out", ⟨(.const 0), []⟩⟩ ⟨"r.vok", ⟨(.const 0), []⟩⟩ ⟨"r.out", ⟨(.const 0), []⟩⟩,
  .select ⟨"r.vok", ⟨(.const 0), []⟩⟩ ⟨"r.sel", ⟨(.const 0), []⟩⟩ ⟨"r.vok", ⟨(.const 0), []⟩⟩ ⟨"r.sel", ⟨(.const 0), []⟩⟩]

/-- The middle of `key`: the simulated trapdoor, the box rejection and the answer word. -/
def keyMid : List Node := [
  .copy ⟨"r.Acur", ⟨(.const 0), []⟩⟩ ⟨"r.mpk", ⟨(.mul (.const (C.oenv "oA0")) (.const (C.oenv "N"))), []⟩⟩ (.mul (.const (C.oenv "M4")) (.const (C.oenv "N"))),
  .loop "c" (.const (C.oenv "C2")) (
    .loop "w" (.const (C.oenv "mb")) (
    .copy ⟨"r.R", ⟨(.const 0), [("w", (.mul (.const (C.oenv "C2")) (.const (C.oenv "N")))), ("c", (.const (C.oenv "N")))]⟩⟩ ⟨"r.Zm", ⟨(.mul (.mul (.const (C.oenv "oR0")) (.const (C.oenv "mb"))) (.const (C.oenv "N"))), [("c", (.mul (.const (C.oenv "mb")) (.const (C.oenv "N")))), ("w", (.const (C.oenv "N")))]⟩⟩ (.const (C.oenv "N")))),
  .loop "i" (.const (C.oenv "kk")) (
    .seq [
    .call ⟨Arch.GInvT, Arch.GInvT.tm⟩ [(.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Acur", ⟨(.const 0), []⟩⟩] [⟨"r.VA", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const (C.oenv "M4")), (.const (C.oenv "G4")), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.mpk", ⟨(.mul (.add (.const (C.oenv "oAin")) (.mul (.var "i") (.const (C.oenv "AD")))) (.const (C.oenv "N"))), []⟩⟩, ⟨"r.VA", ⟨(.const 0), []⟩⟩] [⟨"r.Ar", ⟨(.const 0), []⟩⟩],
    .copy ⟨"r.Cm", ⟨(.const 0), []⟩⟩ ⟨"r.mpk", ⟨(.mul (.add (.const (C.oenv "oa")) (.mul (.var "i") (.const (C.oenv "C2")))) (.const (C.oenv "N"))), []⟩⟩ (.mul (.const (C.oenv "C2")) (.const (C.oenv "N"))),
    .copy ⟨"r.Cm", ⟨(.mul (.const (C.oenv "C2")) (.const (C.oenv "N"))), []⟩⟩ ⟨"r.ct", ⟨(.mul (.add (.const (C.oenv "ccb")) (.mul (.var "i") (.const (C.oenv "C2")))) (.const (C.oenv "N"))), []⟩⟩ (.mul (.const (C.oenv "C2")) (.const (C.oenv "N"))),
    .call ⟨Arch.GInvT, Arch.GInvT.tm⟩ [(.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Cm", ⟨(.const 0), []⟩⟩] [⟨"r.VC", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const (C.oenv "nL")), (.const (C.oenv "C2")), (.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.R", ⟨(.const 0), []⟩⟩, ⟨"r.VC", ⟨(.const 0), []⟩⟩] [⟨"r.Rr", ⟨(.const 0), []⟩⟩],
    .loop "c" (.const (C.oenv "C2")) (
    .seq [
    .call ⟨Arch.VecMat, Arch.VecMat.tm⟩ [(.const (C.oenv "G4")), (.const (C.oenv "mb")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.VA", ⟨(.const 0), []⟩⟩, ⟨"r.Zm", ⟨(.mul (.mul (.add (.const (C.oenv "oIn")) (.mul (.var "i") (.const (C.oenv "CD")))) (.const (C.oenv "mb"))) (.const (C.oenv "N"))), [("c", (.mul (.mul (.const (C.oenv "G4")) (.const (C.oenv "mb"))) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.sv", ⟨(.const 0), []⟩⟩],
    .loop "w" (.const (C.oenv "mb")) (
    .call ⟨Arch.RAdd, Arch.RAdd.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Rr", ⟨(.const 0), [("w", (.mul (.const (C.oenv "C2")) (.const (C.oenv "N")))), ("c", (.const (C.oenv "N")))]⟩⟩, ⟨"r.sv", ⟨(.const 0), [("w", (.const (C.oenv "N")))]⟩⟩] [⟨"r.Rr", ⟨(.const 0), [("w", (.mul (.const (C.oenv "C2")) (.const (C.oenv "N")))), ("c", (.const (C.oenv "N")))]⟩⟩])]),
    .call ⟨Arch.MonoMul, Arch.MonoMul.tm⟩ [(.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "b")), (.const 1)] [⟨"r.zst", ⟨(.var "i"), []⟩⟩] [⟨"r.mu", ⟨(.const 0), []⟩⟩],
    .loop "c" (.const (C.oenv "C2")) (
    .seq [
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const (C.oenv "mb")), (.const 1), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Zm", ⟨(.mul (.mul (.mul (.var "i") (.const (C.oenv "C2"))) (.const (C.oenv "mb"))) (.const (C.oenv "N"))), [("c", (.mul (.const (C.oenv "mb")) (.const (C.oenv "N"))))]⟩⟩, ⟨"r.mu", ⟨(.const 0), []⟩⟩] [⟨"r.sv", ⟨(.const 0), []⟩⟩],
    .loop "w" (.const (C.oenv "mb")) (
    .call ⟨Arch.RAdd, Arch.RAdd.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Rr", ⟨(.const 0), [("w", (.mul (.const (C.oenv "C2")) (.const (C.oenv "N")))), ("c", (.const (C.oenv "N")))]⟩⟩, ⟨"r.sv", ⟨(.const 0), [("w", (.const (C.oenv "N")))]⟩⟩] [⟨"r.Rr", ⟨(.const 0), [("w", (.mul (.const (C.oenv "C2")) (.const (C.oenv "N")))), ("c", (.const (C.oenv "N")))]⟩⟩])]),
    .call ⟨Arch.MonoMul, Arch.MonoMul.tm⟩ [(.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "b")), (.const 1)] [⟨"r.ust", ⟨(.var "i"), []⟩⟩] [⟨"r.mu2", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.LutCoefs, Arch.LutCoefs.tm⟩ [(.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "b")), (.const (C.oenv "b"))] [⟨"r.tab", ⟨(.mul (.var "i") (.const (C.oenv "W"))), []⟩⟩, ⟨"r.mode", ⟨(.var "i"), []⟩⟩] [⟨"r.coef", ⟨(.const 0), []⟩⟩],
    .loop "t" (.const (C.oenv "b")) (
    .loop "j" (.pow2 (.var "t")) (
    .seq [
    .seq [
    .call ⟨Arch.Aut, Arch.Aut.tm⟩ [(.const (C.oenv "M4")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "W")), (.pow2 (.var "t")), (.const 0)] [⟨"r.Ar", ⟨(.mul (.mul (.var "j") (.const (C.oenv "M4"))) (.const (C.oenv "N"))), []⟩⟩] [⟨"r.Ak", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.GInvT, Arch.GInvT.tm⟩ [(.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Ak", ⟨(.const 0), []⟩⟩] [⟨"r.VA", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const (C.oenv "M4")), (.const (C.oenv "G4")), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.mpk", ⟨(.mul (.add (.const (C.oenv "oAaut")) (.mul (.var "t") (.const (C.oenv "AD")))) (.const (C.oenv "N"))), []⟩⟩, ⟨"r.VA", ⟨(.const 0), []⟩⟩] [⟨"r.Mid", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.GInvT, Arch.GInvT.tm⟩ [(.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Mid", ⟨(.const 0), []⟩⟩] [⟨"r.VM", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const 2), (.const (C.oenv "C2")), (.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.mpk", ⟨(.mul (.add (.const (C.oenv "oH")) (.mul (.mul (.const 2) (.var "t")) (.const (C.oenv "M4")))) (.const (C.oenv "N"))), []⟩⟩, ⟨"r.VM", ⟨(.const 0), []⟩⟩] [⟨"r.Ar", ⟨(.mul (.mul (.add (.pow2 (.var "t")) (.var "j")) (.const (C.oenv "M4"))) (.const (C.oenv "N"))), []⟩⟩]],
    .seq [
    .call ⟨Arch.RotBlocks, Arch.RotBlocks.tm⟩ [(.const (C.oenv "W")), (.mul (.mul (.const (C.oenv "mb")) (.const (C.oenv "C2"))) (.const (C.oenv "N"))), (.const (C.oenv "K")), (.pow2 (.var "t")), (.const 0)] [⟨"r.Rr", ⟨(.mul (.mul (.var "j") (.const (C.oenv "nR"))) (.const (C.oenv "N"))), []⟩⟩] [⟨"r.Rp", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.RotBlocks, Arch.RotBlocks.tm⟩ [(.const (C.oenv "W")), (.mul (.mul (.mul (.const (C.oenv "J2")) (.const (C.oenv "C2"))) (.const (C.oenv "C2"))) (.const (C.oenv "N"))), (.const (C.oenv "K")), (.pow2 (.var "t")), (.const 0)] [⟨"r.Rr", ⟨(.mul (.add (.mul (.var "j") (.const (C.oenv "nR"))) (.mul (.mul (.const (C.oenv "W")) (.const (C.oenv "mb"))) (.const (C.oenv "C2")))) (.const (C.oenv "N"))), []⟩⟩] [⟨"r.Rp", ⟨(.mul (.mul (.mul (.const (C.oenv "W")) (.const (C.oenv "mb"))) (.const (C.oenv "C2"))) (.const (C.oenv "N"))), []⟩⟩],
    .call ⟨Arch.Aut, Arch.Aut.tm⟩ [(.const (C.oenv "nR")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "W")), (.pow2 (.var "t")), (.const 0)] [⟨"r.Rp", ⟨(.const 0), []⟩⟩] [⟨"r.Rp", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.Aut, Arch.Aut.tm⟩ [(.const (C.oenv "M4")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "W")), (.pow2 (.var "t")), (.const 0)] [⟨"r.mpk", ⟨(.mul (.add (.const (C.oenv "oH")) (.mul (.add (.mul (.const 2) (.var "t")) (.const 1)) (.const (C.oenv "M4")))) (.const (C.oenv "N"))), []⟩⟩] [⟨"r.Gc", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.Aut, Arch.Aut.tm⟩ [(.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "W")), (.pow2 (.var "t")), (.const 0)] [⟨"r.ct", ⟨(.mul (.add (.const (C.oenv "ch")) (.mul (.add (.mul (.const 2) (.var "t")) (.const 1)) (.const (C.oenv "C2")))) (.const (C.oenv "N"))), []⟩⟩] [⟨"r.g2", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.RSub, Arch.RSub.tm⟩ [(.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Gc", ⟨(.mul (.const (C.oenv "C2")) (.const (C.oenv "N"))), []⟩⟩, ⟨"r.g2", ⟨(.const 0), []⟩⟩] [⟨"r.Gc", ⟨(.mul (.const (C.oenv "C2")) (.const (C.oenv "N"))), []⟩⟩],
    .call ⟨Arch.GInvT, Arch.GInvT.tm⟩ [(.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Gc", ⟨(.const 0), []⟩⟩] [⟨"r.VC", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const (C.oenv "nL")), (.const (C.oenv "C2")), (.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Rp", ⟨(.const 0), []⟩⟩, ⟨"r.VC", ⟨(.const 0), []⟩⟩] [⟨"r.Rr", ⟨(.mul (.mul (.add (.pow2 (.var "t")) (.var "j")) (.const (C.oenv "nR"))) (.const (C.oenv "N"))), []⟩⟩],
    .loop "c" (.const (C.oenv "C2")) (
    .seq [
    .call ⟨Arch.VecMat, Arch.VecMat.tm⟩ [(.const (C.oenv "G4")), (.const (C.oenv "mb")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.VA", ⟨(.const 0), []⟩⟩, ⟨"r.Zm", ⟨(.mul (.mul (.add (.const (C.oenv "oAu")) (.mul (.var "t") (.const (C.oenv "CD")))) (.const (C.oenv "mb"))) (.const (C.oenv "N"))), [("c", (.mul (.mul (.const (C.oenv "G4")) (.const (C.oenv "mb"))) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.sv", ⟨(.const 0), []⟩⟩],
    .loop "w" (.const (C.oenv "mb")) (
    .call ⟨Arch.RAdd, Arch.RAdd.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Rr", ⟨(.mul (.add (.mul (.add (.pow2 (.var "t")) (.var "j")) (.const (C.oenv "nR"))) (.mul (.mul (.pow2 (.var "t")) (.const (C.oenv "mb"))) (.const (C.oenv "C2")))) (.const (C.oenv "N"))), [("w", (.mul (.const (C.oenv "C2")) (.const (C.oenv "N")))), ("c", (.const (C.oenv "N")))]⟩⟩, ⟨"r.sv", ⟨(.const 0), [("w", (.const (C.oenv "N")))]⟩⟩] [⟨"r.Rr", ⟨(.mul (.add (.mul (.add (.pow2 (.var "t")) (.var "j")) (.const (C.oenv "nR"))) (.mul (.mul (.pow2 (.var "t")) (.const (C.oenv "mb"))) (.const (C.oenv "C2")))) (.const (C.oenv "N"))), [("w", (.mul (.const (C.oenv "C2")) (.const (C.oenv "N")))), ("c", (.const (C.oenv "N")))]⟩⟩])]),
    .call ⟨Arch.Aut, Arch.Aut.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "W")), (.var "j"), (.const 0)] [⟨"r.mu2", ⟨(.const 0), []⟩⟩] [⟨"r.mj", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.Aut, Arch.Aut.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "W")), (.pow2 (.var "t")), (.const 0)] [⟨"r.mj", ⟨(.const 0), []⟩⟩] [⟨"r.mj", ⟨(.const 0), []⟩⟩],
    .loop "c" (.const (C.oenv "C2")) (
    .call ⟨Arch.RAdd, Arch.RAdd.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Rr", ⟨(.mul (.add (.mul (.add (.pow2 (.var "t")) (.var "j")) (.const (C.oenv "nR"))) (.mul (.add (.mul (.const (C.oenv "W")) (.const (C.oenv "mb"))) (.mul (.add (.add (.mul (.pow2 (.var "t")) (.const (C.oenv "J2"))) (.mul (.const 2) (.var "t"))) (.const 1)) (.const (C.oenv "C2")))) (.const (C.oenv "C2")))) (.const (C.oenv "N"))), [("c", (.mul (.add (.const (C.oenv "C2")) (.const 1)) (.const (C.oenv "N"))))]⟩⟩, ⟨"r.mj", ⟨(.const 0), []⟩⟩] [⟨"r.Rr", ⟨(.mul (.add (.mul (.add (.pow2 (.var "t")) (.var "j")) (.const (C.oenv "nR"))) (.mul (.add (.mul (.const (C.oenv "W")) (.const (C.oenv "mb"))) (.mul (.add (.add (.mul (.pow2 (.var "t")) (.const (C.oenv "J2"))) (.mul (.const 2) (.var "t"))) (.const 1)) (.const (C.oenv "C2")))) (.const (C.oenv "C2")))) (.const (C.oenv "N"))), [("c", (.mul (.add (.const (C.oenv "C2")) (.const 1)) (.const (C.oenv "N"))))]⟩⟩]),
    .loop "c" (.const (C.oenv "C2")) (
    .loop "d" (.const (C.oenv "C2")) (
    .call ⟨Arch.RAdd, Arch.RAdd.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Rr", ⟨(.mul (.add (.mul (.add (.pow2 (.var "t")) (.var "j")) (.const (C.oenv "nR"))) (.mul (.add (.mul (.const (C.oenv "W")) (.const (C.oenv "mb"))) (.mul (.mul (.const 2) (.var "t")) (.const (C.oenv "C2")))) (.const (C.oenv "C2")))) (.const (C.oenv "N"))), [("c", (.mul (.const (C.oenv "C2")) (.const (C.oenv "N")))), ("d", (.const (C.oenv "N")))]⟩⟩, ⟨"r.VM", ⟨(.const 0), [("d", (.mul (.const (C.oenv "C2")) (.const (C.oenv "N")))), ("c", (.const (C.oenv "N")))]⟩⟩] [⟨"r.Rr", ⟨(.mul (.add (.mul (.add (.pow2 (.var "t")) (.var "j")) (.const (C.oenv "nR"))) (.mul (.add (.mul (.const (C.oenv "W")) (.const (C.oenv "mb"))) (.mul (.mul (.const 2) (.var "t")) (.const (C.oenv "C2")))) (.const (C.oenv "C2")))) (.const (C.oenv "N"))), [("c", (.mul (.const (C.oenv "C2")) (.const (C.oenv "N")))), ("d", (.const (C.oenv "N")))]⟩⟩]))]])),
    .copy ⟨"r.Acur", ⟨(.const 0), []⟩⟩ ⟨"r.zero", ⟨(.const 0), []⟩⟩ (.mul (.const (C.oenv "M4")) (.const (C.oenv "N"))),
    .call ⟨Arch.Mask, Arch.Mask.tm⟩ [(.mul (.const (C.oenv "nR")) (.const (C.oenv "N"))), (.const (C.oenv "K"))] [⟨"r.zbit", ⟨(.const 0), []⟩⟩, ⟨"r.R", ⟨(.const 0), []⟩⟩] [⟨"r.R", ⟨(.const 0), []⟩⟩],
    .loop "j" (.const (C.oenv "W")) (
    .seq [
    .seq [
    .call ⟨Arch.ScaleG, Arch.ScaleG.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.coef", ⟨(.mul (.var "j") (.const (C.oenv "N"))), []⟩⟩, ⟨"r.e10", ⟨(.const 0), []⟩⟩] [⟨"r.aG", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.ScaleG, Arch.ScaleG.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.coef", ⟨(.mul (.var "j") (.const (C.oenv "N"))), []⟩⟩, ⟨"r.e01", ⟨(.const 0), []⟩⟩] [⟨"r.aG", ⟨(.mul (.const (C.oenv "C2")) (.const (C.oenv "N"))), []⟩⟩],
    .call ⟨Arch.GInvT, Arch.GInvT.tm⟩ [(.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.aG", ⟨(.const 0), []⟩⟩] [⟨"r.VG", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const 2), (.const (C.oenv "C2")), (.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Ar", ⟨(.mul (.mul (.var "j") (.const (C.oenv "M4"))) (.const (C.oenv "N"))), []⟩⟩, ⟨"r.VG", ⟨(.const 0), []⟩⟩] [⟨"r.tA", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.RAdd, Arch.RAdd.tm⟩ [(.const (C.oenv "M4")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Acur", ⟨(.const 0), []⟩⟩, ⟨"r.tA", ⟨(.const 0), []⟩⟩] [⟨"r.Acur", ⟨(.const 0), []⟩⟩]],
    .seq [
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const (C.oenv "nL")), (.const (C.oenv "C2")), (.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Rr", ⟨(.mul (.mul (.var "j") (.const (C.oenv "nR"))) (.const (C.oenv "N"))), []⟩⟩, ⟨"r.VG", ⟨(.const 0), []⟩⟩] [⟨"r.tR", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.RAdd, Arch.RAdd.tm⟩ [(.const (C.oenv "nR")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.R", ⟨(.const 0), []⟩⟩, ⟨"r.tR", ⟨(.const 0), []⟩⟩] [⟨"r.R", ⟨(.const 0), []⟩⟩]]])]),
  .loop "c" (.const (C.oenv "C2")) (
    .copy ⟨"r.Vr", ⟨(.mul (.const (C.oenv "nR")) (.const (C.oenv "N"))), [("c", (.mul (.add (.const (C.oenv "C2")) (.const 1)) (.const (C.oenv "N"))))]⟩⟩ ⟨"r.one", ⟨(.const 0), []⟩⟩ (.const (C.oenv "N"))),
  .call ⟨Arch.RSub, Arch.RSub.tm⟩ [(.mul (.const (C.oenv "nL")) (.const (C.oenv "C2"))), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Vr", ⟨(.const 0), []⟩⟩, ⟨"r.R", ⟨(.const 0), []⟩⟩] [⟨"r.Vr", ⟨(.const 0), []⟩⟩],
  .loop "t" (.const (C.oenv "b")) (
    .loop "j" (.pow2 (.var "t")) (
    .seq [
    .call ⟨Arch.Aut, Arch.Aut.tm⟩ [(.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "W")), (.var "j"), (.const 0)] [⟨"r.mpk", ⟨(.mul (.add (.const (C.oenv "oH")) (.mul (.mul (.const 2) (.var "t")) (.const (C.oenv "M4")))) (.const (C.oenv "N"))), []⟩⟩] [⟨"r.ck", ⟨(.const 0), []⟩⟩],
    .copy ⟨"r.Gt", ⟨(.const 0), []⟩⟩ ⟨"r.ck", ⟨(.const 0), []⟩⟩ (.mul (.const (C.oenv "C2")) (.const (C.oenv "N"))),
    .call ⟨Arch.GInvT, Arch.GInvT.tm⟩ [(.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Gt", ⟨(.const 0), []⟩⟩] [⟨"r.VY", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const (C.oenv "nLp")), (.const (C.oenv "C2")), (.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Vr", ⟨(.mul (.mul (.var "j") (.const (C.oenv "nV"))) (.const (C.oenv "N"))), []⟩⟩, ⟨"r.VY", ⟨(.const 0), []⟩⟩] [⟨"r.Vr", ⟨(.mul (.mul (.add (.pow2 (.var "t")) (.var "j")) (.const (C.oenv "nV"))) (.const (C.oenv "N"))), []⟩⟩],
    .loop "c" (.const (C.oenv "C2")) (
    .call ⟨Arch.RSub, Arch.RSub.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Vr", ⟨(.mul (.add (.mul (.add (.pow2 (.var "t")) (.var "j")) (.const (C.oenv "nV"))) (.mul (.add (.mul (.const (C.oenv "W")) (.const (C.oenv "mb"))) (.mul (.add (.mul (.var "j") (.const (C.oenv "J2"))) (.mul (.const 2) (.var "t"))) (.const (C.oenv "C2")))) (.const (C.oenv "C2")))) (.const (C.oenv "N"))), [("c", (.mul (.add (.const (C.oenv "C2")) (.const 1)) (.const (C.oenv "N"))))]⟩⟩, ⟨"r.one", ⟨(.const 0), []⟩⟩] [⟨"r.Vr", ⟨(.mul (.add (.mul (.add (.pow2 (.var "t")) (.var "j")) (.const (C.oenv "nV"))) (.mul (.add (.mul (.const (C.oenv "W")) (.const (C.oenv "mb"))) (.mul (.add (.mul (.var "j") (.const (C.oenv "J2"))) (.mul (.const 2) (.var "t"))) (.const (C.oenv "C2")))) (.const (C.oenv "C2")))) (.const (C.oenv "N"))), [("c", (.mul (.add (.const (C.oenv "C2")) (.const 1)) (.const (C.oenv "N"))))]⟩⟩])])),
  .loop "i" (.const (C.oenv "W")) (
    .call ⟨Arch.SampleBox, Arch.SampleBox.tm⟩ [(.const (C.oenv "mb")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "bxB"))] [] [⟨"r.key", ⟨(.const 0), [("i", (.mul (.const (C.oenv "BC")) (.const (C.oenv "N"))))]⟩⟩]),
  .call ⟨Arch.SampleBox, Arch.SampleBox.tm⟩ [(.add (.mul (.mul (.const (C.oenv "W")) (.const (C.oenv "J2"))) (.const (C.oenv "C2"))) (.const (C.oenv "C2"))), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "bxB"))] [] [⟨"r.key", ⟨(.mul (.const (C.oenv "kE")) (.const (C.oenv "N"))), []⟩⟩],
  .seq [
    .loop "i" (.const (C.oenv "W")) (
    .seq [
    .call ⟨Arch.Aut, Arch.Aut.tm⟩ [(.const (C.oenv "BC")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "W")), (.var "i"), (.const 0)] [⟨"r.mpk", ⟨(.const 0), []⟩⟩] [⟨"r.sB", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.VecMat, Arch.VecMat.tm⟩ [(.const (C.oenv "BC")), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.sB", ⟨(.const 0), []⟩⟩, ⟨"r.key", ⟨(.const 0), [("i", (.mul (.const (C.oenv "BC")) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.yk", ⟨(.const 0), [("i", (.const (C.oenv "N")))]⟩⟩],
    .loop "k" (.const (C.oenv "J2")) (
    .seq [
    .call ⟨Arch.Aut, Arch.Aut.tm⟩ [(.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "W")), (.var "i"), (.const 0)] [⟨"r.mpk", ⟨(.mul (.const (C.oenv "oH")) (.const (C.oenv "N"))), [("k", (.mul (.const (C.oenv "M4")) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.ck", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.VecMat, Arch.VecMat.tm⟩ [(.const (C.oenv "C2")), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.ck", ⟨(.const 0), []⟩⟩, ⟨"r.key", ⟨(.mul (.const (C.oenv "kE")) (.const (C.oenv "N"))), [("i", (.mul (.mul (.const (C.oenv "J2")) (.const (C.oenv "C2"))) (.const (C.oenv "N")))), ("k", (.mul (.const (C.oenv "C2")) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.r1", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.RAdd, Arch.RAdd.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.yk", ⟨(.const 0), [("i", (.const (C.oenv "N")))]⟩⟩, ⟨"r.r1", ⟨(.const 0), []⟩⟩] [⟨"r.yk", ⟨(.const 0), [("i", (.const (C.oenv "N")))]⟩⟩]])]),
    .loop "t" (.const (C.oenv "b")) (
    .seq [
    .loop "i" (.const (C.oenv "W")) (
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const 1), (.const (C.oenv "C2")), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.g0", ⟨(.const 0), []⟩⟩, ⟨"r.key", ⟨(.mul (.const (C.oenv "kE")) (.const (C.oenv "N"))), [("i", (.mul (.mul (.const (C.oenv "J2")) (.const (C.oenv "C2"))) (.const (C.oenv "N")))), ("t", (.mul (.mul (.const 2) (.const (C.oenv "C2"))) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.gk", ⟨(.const 0), [("i", (.const (C.oenv "N")))]⟩⟩]),
    .call ⟨Arch.RotBlocks, Arch.RotBlocks.tm⟩ [(.const (C.oenv "W")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.pow2 (.var "t")), (.const 0)] [⟨"r.gk", ⟨(.const 0), []⟩⟩] [⟨"r.tg2", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.RSub, Arch.RSub.tm⟩ [(.const (C.oenv "W")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.yk", ⟨(.const 0), []⟩⟩, ⟨"r.tg2", ⟨(.const 0), []⟩⟩] [⟨"r.yk", ⟨(.const 0), []⟩⟩],
    .loop "i" (.const (C.oenv "W")) (
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const 1), (.const (C.oenv "C2")), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.g0", ⟨(.const 0), []⟩⟩, ⟨"r.key", ⟨(.mul (.add (.const (C.oenv "kE")) (.const (C.oenv "C2"))) (.const (C.oenv "N"))), [("i", (.mul (.mul (.const (C.oenv "J2")) (.const (C.oenv "C2"))) (.const (C.oenv "N")))), ("t", (.mul (.mul (.const 2) (.const (C.oenv "C2"))) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.gk", ⟨(.const 0), [("i", (.const (C.oenv "N")))]⟩⟩]),
    .call ⟨Arch.RotBlocks, Arch.RotBlocks.tm⟩ [(.const (C.oenv "W")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.pow2 (.var "t")), (.const 1)] [⟨"r.gk", ⟨(.const 0), []⟩⟩] [⟨"r.tg2", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.RSub, Arch.RSub.tm⟩ [(.const (C.oenv "W")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.yk", ⟨(.const 0), []⟩⟩, ⟨"r.tg2", ⟨(.const 0), []⟩⟩] [⟨"r.yk", ⟨(.const 0), []⟩⟩]]),
    .call ⟨Arch.VecMat, Arch.VecMat.tm⟩ [(.const (C.oenv "C2")), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Acur", ⟨(.const 0), []⟩⟩, ⟨"r.key", ⟨(.mul (.const (C.oenv "kL")) (.const (C.oenv "N"))), []⟩⟩] [⟨"r.r1", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.RAdd, Arch.RAdd.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.yk", ⟨(.const 0), []⟩⟩, ⟨"r.r1", ⟨(.const 0), []⟩⟩] [⟨"r.yk", ⟨(.const 0), []⟩⟩]],
  .copy ⟨"r.tg", ⟨(.const 0), []⟩⟩ ⟨"r.mpk", ⟨(.mul (.const (C.oenv "od")) (.const (C.oenv "N"))), []⟩⟩ (.const (C.oenv "N")),
  .call ⟨Arch.RSub, Arch.RSub.tm⟩ [(.const (C.oenv "W")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.tg", ⟨(.const 0), []⟩⟩, ⟨"r.yk", ⟨(.const 0), []⟩⟩] [⟨"r.tg", ⟨(.const 0), []⟩⟩],
  .call ⟨Arch.GDec, Arch.GDec.tm⟩ [(.const (C.oenv "W")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.tg", ⟨(.const 0), []⟩⟩] [⟨"r.zk", ⟨(.const 0), []⟩⟩],
  .loop "i" (.const (C.oenv "W")) (
    .copy ⟨"r.key2", ⟨(.mul (.const (C.oenv "mb")) (.const (C.oenv "N"))), [("i", (.mul (.const (C.oenv "BC")) (.const (C.oenv "N"))))]⟩⟩ ⟨"r.zk", ⟨(.const 0), [("i", (.mul (.const (C.oenv "K")) (.const (C.oenv "N"))))]⟩⟩ (.mul (.const (C.oenv "K")) (.const (C.oenv "N")))),
  .seq [
    .loop "i" (.const (C.oenv "W")) (
    .seq [
    .call ⟨Arch.Aut, Arch.Aut.tm⟩ [(.const (C.oenv "BC")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "W")), (.var "i"), (.const 0)] [⟨"r.mpk", ⟨(.const 0), []⟩⟩] [⟨"r.sB", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.VecMat, Arch.VecMat.tm⟩ [(.const (C.oenv "BC")), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.sB", ⟨(.const 0), []⟩⟩, ⟨"r.key2", ⟨(.const 0), [("i", (.mul (.const (C.oenv "BC")) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.yk2", ⟨(.const 0), [("i", (.const (C.oenv "N")))]⟩⟩],
    .loop "k" (.const (C.oenv "J2")) (
    .seq [
    .call ⟨Arch.Aut, Arch.Aut.tm⟩ [(.const (C.oenv "C2")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "W")), (.var "i"), (.const 0)] [⟨"r.mpk", ⟨(.mul (.const (C.oenv "oH")) (.const (C.oenv "N"))), [("k", (.mul (.const (C.oenv "M4")) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.ck", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.VecMat, Arch.VecMat.tm⟩ [(.const (C.oenv "C2")), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.ck", ⟨(.const 0), []⟩⟩, ⟨"r.key2", ⟨(.mul (.const (C.oenv "kE")) (.const (C.oenv "N"))), [("i", (.mul (.mul (.const (C.oenv "J2")) (.const (C.oenv "C2"))) (.const (C.oenv "N")))), ("k", (.mul (.const (C.oenv "C2")) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.r1", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.RAdd, Arch.RAdd.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.yk2", ⟨(.const 0), [("i", (.const (C.oenv "N")))]⟩⟩, ⟨"r.r1", ⟨(.const 0), []⟩⟩] [⟨"r.yk2", ⟨(.const 0), [("i", (.const (C.oenv "N")))]⟩⟩]])]),
    .loop "t" (.const (C.oenv "b")) (
    .seq [
    .loop "i" (.const (C.oenv "W")) (
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const 1), (.const (C.oenv "C2")), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.g0", ⟨(.const 0), []⟩⟩, ⟨"r.key2", ⟨(.mul (.const (C.oenv "kE")) (.const (C.oenv "N"))), [("i", (.mul (.mul (.const (C.oenv "J2")) (.const (C.oenv "C2"))) (.const (C.oenv "N")))), ("t", (.mul (.mul (.const 2) (.const (C.oenv "C2"))) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.gk", ⟨(.const 0), [("i", (.const (C.oenv "N")))]⟩⟩]),
    .call ⟨Arch.RotBlocks, Arch.RotBlocks.tm⟩ [(.const (C.oenv "W")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.pow2 (.var "t")), (.const 0)] [⟨"r.gk", ⟨(.const 0), []⟩⟩] [⟨"r.tg2", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.RSub, Arch.RSub.tm⟩ [(.const (C.oenv "W")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.yk2", ⟨(.const 0), []⟩⟩, ⟨"r.tg2", ⟨(.const 0), []⟩⟩] [⟨"r.yk2", ⟨(.const 0), []⟩⟩],
    .loop "i" (.const (C.oenv "W")) (
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const 1), (.const (C.oenv "C2")), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.g0", ⟨(.const 0), []⟩⟩, ⟨"r.key2", ⟨(.mul (.add (.const (C.oenv "kE")) (.const (C.oenv "C2"))) (.const (C.oenv "N"))), [("i", (.mul (.mul (.const (C.oenv "J2")) (.const (C.oenv "C2"))) (.const (C.oenv "N")))), ("t", (.mul (.mul (.const 2) (.const (C.oenv "C2"))) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.gk", ⟨(.const 0), [("i", (.const (C.oenv "N")))]⟩⟩]),
    .call ⟨Arch.RotBlocks, Arch.RotBlocks.tm⟩ [(.const (C.oenv "W")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.pow2 (.var "t")), (.const 1)] [⟨"r.gk", ⟨(.const 0), []⟩⟩] [⟨"r.tg2", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.RSub, Arch.RSub.tm⟩ [(.const (C.oenv "W")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.yk2", ⟨(.const 0), []⟩⟩, ⟨"r.tg2", ⟨(.const 0), []⟩⟩] [⟨"r.yk2", ⟨(.const 0), []⟩⟩]]),
    .call ⟨Arch.VecMat, Arch.VecMat.tm⟩ [(.const (C.oenv "C2")), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Acur", ⟨(.const 0), []⟩⟩, ⟨"r.key2", ⟨(.mul (.const (C.oenv "kL")) (.const (C.oenv "N"))), []⟩⟩] [⟨"r.r1", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.RAdd, Arch.RAdd.tm⟩ [(.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.yk2", ⟨(.const 0), []⟩⟩, ⟨"r.r1", ⟨(.const 0), []⟩⟩] [⟨"r.yk2", ⟨(.const 0), []⟩⟩]],
  .call ⟨Arch.RSub, Arch.RSub.tm⟩ [(.const (C.oenv "W")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.yk2", ⟨(.const 0), []⟩⟩, ⟨"r.tg", ⟨(.const 0), []⟩⟩] [⟨"r.dz", ⟨(.const 0), []⟩⟩],
  .call ⟨Arch.GDec, Arch.GDec.tm⟩ [(.const (C.oenv "W")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.dz", ⟨(.const 0), []⟩⟩] [⟨"r.uu", ⟨(.const 0), []⟩⟩],
  .loop "i" (.const (C.oenv "W")) (
    .seq [
    .copy ⟨"r.up", ⟨(.const 0), []⟩⟩ ⟨"r.uu", ⟨(.const 0), [("i", (.mul (.const (C.oenv "K")) (.const (C.oenv "N"))))]⟩⟩ (.mul (.const (C.oenv "K")) (.const (C.oenv "N"))),
    .call ⟨Arch.MatMulT, Arch.MatMulT.tm⟩ [(.const (C.oenv "nLp")), (.const (C.oenv "C2")), (.const 1), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Vr", ⟨(.const 0), [("i", (.mul (.const (C.oenv "nV")) (.const (C.oenv "N"))))]⟩⟩, ⟨"r.up", ⟨(.const 0), []⟩⟩] [⟨"r.tT", ⟨(.const 0), []⟩⟩],
    .call ⟨Arch.RAdd, Arch.RAdd.tm⟩ [(.const (C.oenv "nLp")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.Tx", ⟨(.const 0), []⟩⟩, ⟨"r.tT", ⟨(.const 0), []⟩⟩] [⟨"r.Tx", ⟨(.const 0), []⟩⟩]]),
  .loop "i" (.const (C.oenv "W")) (
    .seq [
    .call ⟨Arch.RSub, Arch.RSub.tm⟩ [(.const (C.oenv "mb")), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.key", ⟨(.const 0), [("i", (.mul (.const (C.oenv "BC")) (.const (C.oenv "N"))))]⟩⟩, ⟨"r.Tx", ⟨(.const 0), [("i", (.mul (.const (C.oenv "mb")) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.key", ⟨(.const 0), [("i", (.mul (.const (C.oenv "BC")) (.const (C.oenv "N"))))]⟩⟩],
    .copy ⟨"r.key", ⟨(.mul (.const (C.oenv "mb")) (.const (C.oenv "N"))), [("i", (.mul (.const (C.oenv "BC")) (.const (C.oenv "N"))))]⟩⟩ ⟨"r.zk", ⟨(.const 0), [("i", (.mul (.const (C.oenv "K")) (.const (C.oenv "N"))))]⟩⟩ (.mul (.const (C.oenv "K")) (.const (C.oenv "N")))]),
  .call ⟨Arch.RSub, Arch.RSub.tm⟩ [(.add (.mul (.mul (.const (C.oenv "W")) (.const (C.oenv "J2"))) (.const (C.oenv "C2"))) (.const (C.oenv "C2"))), (.const (C.oenv "N")), (.const (C.oenv "K"))] [⟨"r.key", ⟨(.mul (.const (C.oenv "kE")) (.const (C.oenv "N"))), []⟩⟩, ⟨"r.Tx", ⟨(.mul (.mul (.const (C.oenv "W")) (.const (C.oenv "mb"))) (.const (C.oenv "N"))), []⟩⟩] [⟨"r.key", ⟨(.mul (.const (C.oenv "kE")) (.const (C.oenv "N"))), []⟩⟩],
  .call ⟨Arch.InBox, Arch.InBox.tm⟩ [(.add (.mul (.mul (.const (C.oenv "W")) (.const (C.oenv "J2"))) (.const (C.oenv "C2"))) (.const (C.oenv "C2"))), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "bxB")), (.const (C.oenv "shB"))] [⟨"r.key", ⟨(.mul (.const (C.oenv "kE")) (.const (C.oenv "N"))), []⟩⟩] [⟨"r.bok", ⟨(.const 0), []⟩⟩],
  .loop "i" (.const (C.oenv "W")) (
    .seq [
    .call ⟨Arch.InBox, Arch.InBox.tm⟩ [(.const (C.oenv "mb")), (.const (C.oenv "N")), (.const (C.oenv "K")), (.const (C.oenv "bxB")), (.const (C.oenv "shB"))] [⟨"r.key", ⟨(.const 0), [("i", (.mul (.const (C.oenv "BC")) (.const (C.oenv "N"))))]⟩⟩] [⟨"r.tok", ⟨(.const 0), []⟩⟩],
    .select ⟨"r.bok", ⟨(.const 0), []⟩⟩ ⟨"r.tok", ⟨(.const 0), []⟩⟩ ⟨"r.bok", ⟨(.const 0), []⟩⟩ ⟨"r.tok", ⟨(.const 0), []⟩⟩]),
  .call ⟨Arch.Mask, Arch.Mask.tm⟩ [(.mul (.const (C.oenv "KC")) (.const (C.oenv "N"))), (.const (C.oenv "K"))] [⟨"r.bok", ⟨(.const 0), []⟩⟩, ⟨"r.key", ⟨(.const 0), []⟩⟩] [⟨"r.key", ⟨(.const 0), []⟩⟩],
  .call ⟨Arch.Unpack, Arch.Unpack.tm⟩ [(.mul (.const (C.oenv "P")) (.const (C.oenv "N"))), (.const (C.oenv "K"))] [⟨"r.mpk", ⟨(.const 0), []⟩⟩] [⟨"r.ans", ⟨(.const 0), []⟩⟩],
  .call ⟨Arch.Unpack, Arch.Unpack.tm⟩ [(.mul (.const (C.oenv "KC")) (.const (C.oenv "N"))), (.const (C.oenv "K"))] [⟨"r.key", ⟨(.const 0), []⟩⟩] [⟨"r.ans", ⟨(.const (C.oenv "Lmpk")), []⟩⟩]]

/-- The end of `key`: the length of the answer. -/
def keyEnd : List Node := [
  .select ⟨"r.al", ⟨(.const 0), []⟩⟩ ⟨"r.vok", ⟨(.const 0), []⟩⟩ ⟨"r.Kn", ⟨(.const 0), []⟩⟩ ⟨"r.zw", ⟨(.const 0), []⟩⟩]

theorem ownNode_key : ownNode C "key" = .seq (keyHead C ++ keyMid C ++ keyEnd) := by
  rfl

@[simp] theorem ob_Acur : (oimp C).buffer? "r.Acur" = some ⟨"r.Acur", .const (C.oenv "M4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_Ak : (oimp C).buffer? "r.Ak" = some ⟨"r.Ak", .const (C.oenv "M4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_Ar : (oimp C).buffer? "r.Ar" = some ⟨"r.Ar", .const (C.oenv "W" * C.oenv "M4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_Cm : (oimp C).buffer? "r.Cm" = some ⟨"r.Cm", .const (C.oenv "M4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_Gc : (oimp C).buffer? "r.Gc" = some ⟨"r.Gc", .const (C.oenv "M4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_Gt : (oimp C).buffer? "r.Gt" = some ⟨"r.Gt", .const (C.oenv "M4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_Kn : (oimp C).buffer? "r.Kn" = some ⟨"r.Kn", .const (1), .const (C.oenv "Wq")⟩ := rfl
@[simp] theorem ob_Mid : (oimp C).buffer? "r.Mid" = some ⟨"r.Mid", .const (C.oenv "M4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_R : (oimp C).buffer? "r.R" = some ⟨"r.R", .const (C.oenv "nR" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_Rp : (oimp C).buffer? "r.Rp" = some ⟨"r.Rp", .const (C.oenv "nR" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_Rr : (oimp C).buffer? "r.Rr" = some ⟨"r.Rr", .const (C.oenv "W" * C.oenv "nR" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_Tx : (oimp C).buffer? "r.Tx" = some ⟨"r.Tx", .const (C.oenv "nLp" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_VA : (oimp C).buffer? "r.VA" = some ⟨"r.VA", .const (C.oenv "G4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_VC : (oimp C).buffer? "r.VC" = some ⟨"r.VC", .const (C.oenv "G4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_VG : (oimp C).buffer? "r.VG" = some ⟨"r.VG", .const (C.oenv "G4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_VM : (oimp C).buffer? "r.VM" = some ⟨"r.VM", .const (C.oenv "G4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_VY : (oimp C).buffer? "r.VY" = some ⟨"r.VY", .const (C.oenv "G4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_Vr : (oimp C).buffer? "r.Vr" = some ⟨"r.Vr", .const (C.oenv "W" * C.oenv "nV" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_Zm : (oimp C).buffer? "r.Zm" = some ⟨"r.Zm", .const (C.oenv "nP" * C.oenv "mb" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_aG : (oimp C).buffer? "r.aG" = some ⟨"r.aG", .const (C.oenv "M4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_al : (oimp C).buffer? "r.al" = some ⟨"r.al", .const (1), .const (C.oenv "Wq")⟩ := rfl
@[simp] theorem ob_ans : (oimp C).buffer? "r.ans" = some ⟨"r.ans", .const (C.oenv "Lans"), .const (1)⟩ := rfl
@[simp] theorem ob_bok : (oimp C).buffer? "r.bok" = some ⟨"r.bok", .const (1), .const (1)⟩ := rfl
@[simp] theorem ob_ck : (oimp C).buffer? "r.ck" = some ⟨"r.ck", .const (C.oenv "C2" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_coef : (oimp C).buffer? "r.coef" = some ⟨"r.coef", .const (C.oenv "W" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_ct : (oimp C).buffer? "r.ct" = some ⟨"r.ct", .const (C.oenv "Cc" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_dz : (oimp C).buffer? "r.dz" = some ⟨"r.dz", .const (C.oenv "W" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_e01 : (oimp C).buffer? "r.e01" = some ⟨"r.e01", .const (2 * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_e10 : (oimp C).buffer? "r.e10" = some ⟨"r.e10", .const (2 * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_g0 : (oimp C).buffer? "r.g0" = some ⟨"r.g0", .const (C.oenv "C2" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_g2 : (oimp C).buffer? "r.g2" = some ⟨"r.g2", .const (C.oenv "C2" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_gk : (oimp C).buffer? "r.gk" = some ⟨"r.gk", .const (C.oenv "W" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_key : (oimp C).buffer? "r.key" = some ⟨"r.key", .const (C.oenv "KC" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_key2 : (oimp C).buffer? "r.key2" = some ⟨"r.key2", .const (C.oenv "KC" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_mj : (oimp C).buffer? "r.mj" = some ⟨"r.mj", .const (C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_mode : (oimp C).buffer? "r.mode" = some ⟨"r.mode", .const (C.oenv "kk"), .const (1)⟩ := rfl
@[simp] theorem ob_mpk : (oimp C).buffer? "r.mpk" = some ⟨"r.mpk", .const (C.oenv "P" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_mu : (oimp C).buffer? "r.mu" = some ⟨"r.mu", .const (C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_mu2 : (oimp C).buffer? "r.mu2" = some ⟨"r.mu2", .const (C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_one : (oimp C).buffer? "r.one" = some ⟨"r.one", .const (C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_out : (oimp C).buffer? "r.out" = some ⟨"r.out", .const (1), .const (1)⟩ := rfl
@[simp] theorem ob_q : (oimp C).buffer? "r.q" = some ⟨"r.q", .const (C.oenv "L"), .const (1)⟩ := rfl
@[simp] theorem ob_ql : (oimp C).buffer? "r.ql" = some ⟨"r.ql", .const (1), .const (C.oenv "Wq")⟩ := rfl
@[simp] theorem ob_r1 : (oimp C).buffer? "r.r1" = some ⟨"r.r1", .const (C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_sB : (oimp C).buffer? "r.sB" = some ⟨"r.sB", .const (C.oenv "BC" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_sel : (oimp C).buffer? "r.sel" = some ⟨"r.sel", .const (1), .const (1)⟩ := rfl
@[simp] theorem ob_sv : (oimp C).buffer? "r.sv" = some ⟨"r.sv", .const (C.oenv "mb" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_tA : (oimp C).buffer? "r.tA" = some ⟨"r.tA", .const (C.oenv "M4" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_tR : (oimp C).buffer? "r.tR" = some ⟨"r.tR", .const (C.oenv "nR" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_tT : (oimp C).buffer? "r.tT" = some ⟨"r.tT", .const (C.oenv "nLp" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_tab : (oimp C).buffer? "r.tab" = some ⟨"r.tab", .const (C.oenv "kk" * C.oenv "W"), .const (C.oenv "b")⟩ := rfl
@[simp] theorem ob_tg : (oimp C).buffer? "r.tg" = some ⟨"r.tg", .const (C.oenv "W" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_tg2 : (oimp C).buffer? "r.tg2" = some ⟨"r.tg2", .const (C.oenv "W" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_tok : (oimp C).buffer? "r.tok" = some ⟨"r.tok", .const (1), .const (1)⟩ := rfl
@[simp] theorem ob_up : (oimp C).buffer? "r.up" = some ⟨"r.up", .const (C.oenv "C2" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_ust : (oimp C).buffer? "r.ust" = some ⟨"r.ust", .const (C.oenv "kk"), .const (C.oenv "b")⟩ := rfl
@[simp] theorem ob_uu : (oimp C).buffer? "r.uu" = some ⟨"r.uu", .const (C.oenv "W" * C.oenv "K" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_vok : (oimp C).buffer? "r.vok" = some ⟨"r.vok", .const (1), .const (1)⟩ := rfl
@[simp] theorem ob_xb : (oimp C).buffer? "r.xb" = some ⟨"r.xb", .const (C.oenv "kk"), .const (8)⟩ := rfl
@[simp] theorem ob_yk : (oimp C).buffer? "r.yk" = some ⟨"r.yk", .const (C.oenv "W" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_yk2 : (oimp C).buffer? "r.yk2" = some ⟨"r.yk2", .const (C.oenv "W" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_zbit : (oimp C).buffer? "r.zbit" = some ⟨"r.zbit", .const (1), .const (1)⟩ := rfl
@[simp] theorem ob_zero : (oimp C).buffer? "r.zero" = some ⟨"r.zero", .const ((C.oenv "M4" + C.oenv "W") * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_zk : (oimp C).buffer? "r.zk" = some ⟨"r.zk", .const (C.oenv "W" * C.oenv "K" * C.oenv "N"), .const (C.oenv "K")⟩ := rfl
@[simp] theorem ob_zst : (oimp C).buffer? "r.zst" = some ⟨"r.zst", .const (C.oenv "kk" + 1), .const (C.oenv "b")⟩ := rfl
@[simp] theorem ob_zw : (oimp C).buffer? "r.zw" = some ⟨"r.zw", .const (1), .const (C.oenv "Wq")⟩ := rfl

end AdvancedCryptography.ExpLUT.Red.Oracle

end
