import PE.ExpLUT.ReductionKeyState
import PE.ExpLUT.ReductionOracleSelMidSamp

/-!
# The preimage nodes of the key channel

One Gaussian draw fills the whole key buffer. The public product, the gadget digits and the
product with the simulated trapdoor then correct the short coordinates. The decomposition below
is definitionally the segment of the own algorithm, as checked by `trapSeg_eq`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

abbrev tailLen (D : Dims) : ℕ := 2 ^ D.b * J2 D * C2 D + C2 D

variable (C : Consts)

/-- The public precision of the Gaussian sampler. -/
abbrev levelSize : Size := .mul (.const 14) (oc C "u")

/-- Size of the helper blocks and last columns. -/
abbrev tailSize : Size :=
  .add (.mul (.mul (oc C "W") (oc C "J2")) (oc C "C2")) (oc C "C2")

abbrev start (b : KB) : Ref := ⟨b.name, ⟨.const 0, []⟩⟩
abbrev offset (b : KB) (o : Size) : Ref := ⟨b.name, ⟨.mul o (oc C "N"), []⟩⟩
abbrev blockI (b : KB) (stride : String) : Ref :=
  ⟨b.name, ⟨.const 0, [("i", .mul (oc C stride) (oc C "N"))]⟩⟩
abbrev slotI (b : KB) : Ref := ⟨b.name, ⟨.const 0, [("i", oc C "N")]⟩⟩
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

abbrev helperRef : Ref :=
  ⟨KB.key.name, ⟨.mul (oc C "kE") (oc C "N"),
    [("i", .mul (.mul (oc C "J2") (oc C "C2")) (oc C "N")),
      ("k", .mul (oc C "C2") (oc C "N"))]⟩⟩

def helperBody : List Node := [
  autI C (oc C "C2")
    ⟨"r.mpk", ⟨.mul (oc C "oH") (oc C "N"), [("k", .mul (oc C "M4") (oc C "N"))]⟩⟩
    (start .ck),
  vm C (oc C "C2") (start .ck) (helperRef C) (start .r1),
  add C (.const 1) (slotI C .yk) (start .r1) (slotI C .yk)]

def rowBody : List Node := [
  autI C (oc C "BC") (start .mpk) (start .sB),
  vm C (oc C "BC") (start .sB) (blockI C .key "BC") (slotI C .yk),
  .loop "k" (oc C "J2") (.seq (helperBody C))]

def gadProd (base : Size) : Node :=
  .call ⟨MatMulT, MatMulT.tm⟩ [.const 1, oc C "C2", .const 1, oc C "N", oc C "K"]
    [start .g0, ⟨KB.key.name, ⟨.mul base (oc C "N"),
      [("i", .mul (.mul (oc C "J2") (oc C "C2")) (oc C "N")),
        ("t", .mul (.mul (.const 2) (oc C "C2")) (oc C "N"))]⟩⟩] [slotI C .gk]

def gadBody (base : Size) (neg : ℕ) : List Node := [
  .loop "i" (oc C "W") (gadProd C base),
  .call ⟨RotBlocks, RotBlocks.tm⟩
    [oc C "W", oc C "N", oc C "K", .pow2 (.var "t"), .const neg] [start .gk] [start .tg2],
  sub C (oc C "W") (start .yk) (start .tg2) (start .yk)]

def rotateBody : List Node :=
  gadBody C (oc C "kE") 0 ++ gadBody C (.add (oc C "kE") (oc C "C2")) 1

/-- The public map on the whole key. -/
def product : Node := .seq [
  .loop "i" (oc C "W") (.seq (rowBody C)),
  .loop "t" (oc C "b") (.seq (rotateBody C)),
  vm C (oc C "C2") (start .Acur) (offset C .key (oc C "kL")) (start .r1),
  add C (.const 1) (start .yk) (start .r1) (start .yk)]

def decompose : List Node := [
  product C,
  .copy (start .tg) (offset C .mpk (oc C "od")) (oc C "N"),
  sub C (oc C "W") (start .tg) (start .yk) (start .tg),
  digits C .tg .zk]

def accumulate : List Node := [
  .copy (start .up) (blockI C .zk "K") (.mul (oc C "K") (oc C "N")),
  .call ⟨MatMulT, MatMulT.tm⟩ [oc C "nLp", oc C "C2", .const 1, oc C "N", oc C "K"]
    [blockI C .Vr "nV", start .up] [start .tT],
  add C (oc C "nLp") (start .Tx) (start .tT) (start .Tx)]

def shiftBody : Node :=
  add C (oc C "mb") (blockI C .key "BC") (blockI C .Tx "mb") (blockI C .key "BC")

def shift : List Node := [
  .loop "i" (oc C "W") (.seq (accumulate C)),
  .loop "i" (oc C "W") (shiftBody C),
  add C (tailSize C) (offset C .key (oc C "kE"))
    (offset C .Tx (.mul (oc C "W") (oc C "mb"))) (offset C .key (oc C "kE"))]

def finish : List Node := [
  .call ⟨Unpack, Unpack.payloadTM⟩ [.mul (oc C "P") (oc C "N"), oc C "K"]
    [start .mpk] [atZero "r.ans"],
  .call ⟨Unpack, Unpack.payloadTM⟩ [.mul (oc C "KC") (oc C "N"), oc C "K"]
    [start .key] [⟨"r.ans", ⟨oc C "Lmpk", []⟩⟩]]

/-- The one draw of the perturbation on all the columns of the key. -/
def draw : Node :=
  .call ⟨SampleGaussian, SampleGaussian.tm⟩ [oc C "KC", oc C "N", oc C "K", levelSize C] []
    [start .key]

theorem trapSeg_eq : trapSeg C = draw C :: (decompose C ++ shift C ++ finish C) := by
  rfl

theorem safe_finish (kA : ℕ) (env : String → ℕ) : SafeAll (oimp C) kA (finish C) env := by
  simp only [finish, atZero, start, oc, KB.name]
  kc_safe

macro "trap_sizes" : tactic => `(tactic|
  simp only [List.map_cons, List.map_nil, Size.eval, oc, tailSize, oe_BC, oe_N, oe_K, oe_J2,
    oe_C2, oe_b, oe_mb, oe_W, oe_nLp, oe_KC, oe_P, tailLen])

macro "trap_idx" : tactic => `(tactic|
  (simp (config := {decide := true}) only [Index.eval, Size.eval, oc, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, bindVar, ite_true, ite_false, oe_N, oe_K, oe_BC, oe_mb, oe_C2,
    oe_M4, oe_J2, oe_nV, oe_kE, oe_kL, oe_od, oe_oH, oe_W] <;> ring))

end AdvancedCryptography.ExpLUT.Red.Key.Trap
