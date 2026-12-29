import PE.ExpLUT.ReductionKeyState
import PE.ExpLUT.ReductionOracleSelMidSamp

/-!
# The box-rejection nodes of the key channel

Both products use the same subcircuit with different inputs and outputs. The decomposition below
is definitionally the segment of the own algorithm, as checked by `trapSeg_eq`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

abbrev tailLen (D : Dims) : ℕ := 2 ^ D.b * J2 D * C2 D + C2 D

variable (C : Consts)

theorem oe_bx : C.oenv "bxB" = boxBits C.S C.κ := by
  rw [oenv_bxB, oenv_u_eq, oenv_b_eq]; rfl

theorem oe_sh : C.oenv "shB" = shiftBits C.S C.κ := by
  rw [oenv_shB, oenv_u_eq, oenv_b_eq]; rfl

/-- Size of the helper blocks and last columns. -/
abbrev tailSize : Size :=
  .add (.mul (.mul (oc C "W") (oc C "J2")) (oc C "C2")) (oc C "C2")

abbrev start (b : KB) : Ref := ⟨b.name, ⟨.const 0, []⟩⟩
abbrev offset (b : KB) (o : Size) : Ref := ⟨b.name, ⟨.mul o (oc C "N"), []⟩⟩
abbrev blockI (b : KB) (stride : String) : Ref :=
  ⟨b.name, ⟨.const 0, [("i", .mul (oc C stride) (oc C "N"))]⟩⟩
abbrev slotI (b : KB) : Ref := ⟨b.name, ⟨.const 0, [("i", oc C "N")]⟩⟩
abbrev betaZ (b : KB) : Ref :=
  ⟨b.name, ⟨.mul (oc C "mb") (oc C "N"), [("i", .mul (oc C "BC") (oc C "N"))]⟩⟩
abbrev atZero (x : String) : Ref := ⟨x, ⟨.const 0, []⟩⟩

abbrev sub (n : Size) (x y z : Ref) : Node :=
  .call ⟨RSub, RSub.tm⟩ [n, oc C "N", oc C "K"] [x, y] [z]
abbrev add (n : Size) (x y z : Ref) : Node :=
  .call ⟨RAdd, RAdd.tm⟩ [n, oc C "N", oc C "K"] [x, y] [z]
abbrev vm (m : Size) (x y z : Ref) : Node :=
  .call ⟨VecMat, VecMat.tm⟩ [m, .const 1, oc C "N", oc C "K"] [x, y] [z]
abbrev autI (n : Size) (x y : Ref) : Node :=
  .call ⟨Aut, Aut.tm⟩ [n, oc C "N", oc C "K", oc C "W", .var "i", .const 0] [x] [y]
abbrev digits (x y : KB) : Node :=
  .call ⟨GDec, GDec.tm⟩ [oc C "W", oc C "N", oc C "K"] [start x] [start y]
abbrev box (n : Size) (x : Ref) : Node :=
  .call ⟨SampleBox, SampleBox.tm⟩ [n, oc C "N", oc C "K", oc C "bxB"] [] [x]
abbrev test (n : Size) (x : Ref) (y : String) : Node :=
  .call ⟨InBox, InBox.tm⟩ [n, oc C "N", oc C "K", oc C "bxB", oc C "shB"] [x] [atZero y]

/-- The two uses of the public map. -/
inductive Pass | short | gad
  deriving DecidableEq

def Pass.src : Pass → KB
  | .short => .key
  | .gad => .key2

def Pass.dst : Pass → KB
  | .short => .yk
  | .gad => .yk2

abbrev helperRef (b : KB) : Ref :=
  ⟨b.name, ⟨.mul (oc C "kE") (oc C "N"),
    [("i", .mul (.mul (oc C "J2") (oc C "C2")) (oc C "N")),
      ("k", .mul (oc C "C2") (oc C "N"))]⟩⟩

def helperBody (d : Pass) : List Node := [
  autI C (oc C "C2")
    ⟨"r.mpk", ⟨.mul (oc C "oH") (oc C "N"), [("k", .mul (oc C "M4") (oc C "N"))]⟩⟩
    (start .ck),
  vm C (oc C "C2") (start .ck) (helperRef C d.src) (start .r1),
  add C (.const 1) (slotI C d.dst) (start .r1) (slotI C d.dst)]

def rowBody (d : Pass) : List Node := [
  autI C (oc C "BC") (start .mpk) (start .sB),
  vm C (oc C "BC") (start .sB) (blockI C d.src "BC") (slotI C d.dst),
  .loop "k" (oc C "J2") (.seq (helperBody C d))]

def gadProd (d : Pass) (base : Size) : Node :=
  .call ⟨MatMulT, MatMulT.tm⟩ [.const 1, oc C "C2", .const 1, oc C "N", oc C "K"]
    [start .g0, ⟨d.src.name, ⟨.mul base (oc C "N"),
      [("i", .mul (.mul (oc C "J2") (oc C "C2")) (oc C "N")),
        ("t", .mul (.mul (.const 2) (oc C "C2")) (oc C "N"))]⟩⟩] [slotI C .gk]

def gadBody (d : Pass) (base : Size) (neg : ℕ) : List Node := [
  .loop "i" (oc C "W") (gadProd C d base),
  .call ⟨RotBlocks, RotBlocks.tm⟩
    [oc C "W", oc C "N", oc C "K", .pow2 (.var "t"), .const neg] [start .gk] [start .tg2],
  sub C (oc C "W") (start d.dst) (start .tg2) (start d.dst)]

def rotateBody (d : Pass) : List Node :=
  gadBody C d (oc C "kE") 0 ++ gadBody C d (.add (oc C "kE") (oc C "C2")) 1

def product (d : Pass) : Node := .seq [
  .loop "i" (oc C "W") (.seq (rowBody C d)),
  .loop "t" (oc C "b") (.seq (rotateBody C d)),
  vm C (oc C "C2") (start .Acur) (offset C d.src (oc C "kL")) (start .r1),
  add C (.const 1) (start d.dst) (start .r1) (start d.dst)]

def copyZ (b : KB) : Node :=
  .copy (betaZ C b) (blockI C .zk "K") (.mul (oc C "K") (oc C "N"))

def decompose : List Node := [
  product C .short,
  .copy (start .tg) (offset C .mpk (oc C "od")) (oc C "N"),
  sub C (oc C "W") (start .tg) (start .yk) (start .tg),
  digits C .tg .zk,
  .loop "i" (oc C "W") (copyZ C .key2),
  product C .gad,
  sub C (oc C "W") (start .yk2) (start .tg) (start .dz),
  digits C .dz .uu]

def accumulate : List Node := [
  .copy (start .up) (blockI C .uu "K") (.mul (oc C "K") (oc C "N")),
  .call ⟨MatMulT, MatMulT.tm⟩ [oc C "nLp", oc C "C2", .const 1, oc C "N", oc C "K"]
    [blockI C .Vr "nV", start .up] [start .tT],
  add C (oc C "nLp") (start .Tx) (start .tT) (start .Tx)]

def shiftBody : List Node := [
  sub C (oc C "mb") (blockI C .key "BC") (blockI C .Tx "mb") (blockI C .key "BC"),
  copyZ C .key]

def shift : List Node := [
  .loop "i" (oc C "W") (.seq (accumulate C)),
  .loop "i" (oc C "W") (.seq (shiftBody C)),
  sub C (tailSize C) (offset C .key (oc C "kE"))
    (offset C .Tx (.mul (oc C "W") (oc C "mb"))) (offset C .key (oc C "kE"))]

def testBody : List Node := [
  test C (oc C "mb") (blockI C .key "BC") "r.tok",
  .select (atZero "r.bok") (atZero "r.tok") (atZero "r.bok") (atZero "r.tok")]

def finish : List Node := [
  test C (tailSize C) (offset C .key (oc C "kE")) "r.bok",
  .loop "i" (oc C "W") (.seq (testBody C)),
  .call ⟨Mask, Mask.tm⟩ [.mul (oc C "KC") (oc C "N"), oc C "K"]
    [atZero "r.bok", start .key] [start .key],
  .call ⟨Unpack, Unpack.tm⟩ [.mul (oc C "P") (oc C "N"), oc C "K"]
    [start .mpk] [atZero "r.ans"],
  .call ⟨Unpack, Unpack.tm⟩ [.mul (oc C "KC") (oc C "N"), oc C "K"]
    [start .key] [⟨"r.ans", ⟨oc C "Lmpk", []⟩⟩]]

def draws : List Node := [
  .loop "i" (oc C "W") (box C (oc C "mb") (blockI C .key "BC")),
  box C (tailSize C) (offset C .key (oc C "kE"))]

theorem trapSeg_eq : trapSeg C = draws C ++ decompose C ++ shift C ++ finish C := by
  rfl

theorem safe_finish (kA : ℕ) (env : String → ℕ) : SafeAll (oimp C) kA (finish C) env := by
  simp only [finish, testBody, test, tailSize, atZero, blockI, start, offset, oc, KB.name]
  kc_safe

macro "trap_sizes" : tactic => `(tactic|
  simp only [List.map_cons, List.map_nil, Size.eval, oc, tailSize, oe_BC, oe_N, oe_K, oe_J2,
    oe_C2, oe_b, oe_mb, oe_W, oe_nLp, oe_bx, oe_sh, oe_KC, oe_P, tailLen])

macro "trap_idx" : tactic => `(tactic|
  (simp (config := {decide := true}) only [Index.eval, Size.eval, oc, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, bindVar, ite_true, ite_false, oe_N, oe_K, oe_BC, oe_mb, oe_C2,
    oe_M4, oe_J2, oe_nV, oe_kE, oe_kL, oe_od, oe_oH, oe_W] <;> ring))

end AdvancedCryptography.ExpLUT.Red.Key.Trap
