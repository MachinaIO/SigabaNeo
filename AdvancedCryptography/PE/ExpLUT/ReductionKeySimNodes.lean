import PE.ExpLUT.ReductionKeyState

/-!
# The simulation part of the key channel

The first three nodes of `keyMid`, with the calls and addresses factored out. `simSeg_eq`
identifies this decomposition with the actual node list by definitional equality.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

variable (C : Consts)

/-- Named sizes that have already been closed in the reduction circuit. -/
def z (x : String) : Size := .const (C.oenv x)

def origin : Index := ⟨.const 0, []⟩

def addr (x : Size) : Index := ⟨.mul x (z C "N"), []⟩

def block (v d : String) : Index := addr C (.mul (.var v) (z C d))

def atBase (o v d : String) : Index :=
  addr C (.add (z C o) (.mul (.var v) (z C d)))

def refK (b : KB) (i : Index := origin) : Ref := ⟨b.name, i⟩

def gi (src dst : KB) : Node :=
  .call ⟨GInvT, GInvT.tm⟩ [z C "C2", z C "N", z C "K"] [refK src] [refK dst]

def mm (m n p : Size) (x y dst : Ref) : Node :=
  .call ⟨MatMulT, MatMulT.tm⟩ [m, n, p, z C "N", z C "K"] [x, y] [dst]

def matProd (m : Size) (x y dst : Ref) : Node := mm C m (z C "C2") (z C "C2") x y dst

def mulDigit (o v : String) (dst : KB) : Node :=
  mm C (z C "M4") (z C "G4") (.const 1) (refK .mpk (atBase C o v "AD"))
    (refK .VA) (refK dst)

def accum (n : Size) (x y : Ref) : Node :=
  .call ⟨RAdd, RAdd.tm⟩ [n, z C "N", z C "K"] [x, y] [x]

def auto (n e : Size) (x : Ref) (dst : KB) : Node :=
  .call ⟨Aut, Aut.tm⟩ [n, z C "N", z C "K", z C "W", e, .const 0] [x] [refK dst]

def pairIdx (o : Size) (u v : String) : Index :=
  ⟨o, [(u, .mul (z C "C2") (z C "N")), (v, z C "N")]⟩

def initial : List Node :=
  [.copy (refK .Acur) (refK .mpk (addr C (z C "oA0"))) (.mul (z C "M4") (z C "N")),
   .loop "c" (z C "C2") (.loop "w" (z C "mb")
    (.copy (refK .R (pairIdx C (.const 0) "w" "c"))
      (refK .Zm ⟨.mul (.mul (z C "oR0") (z C "mb")) (z C "N"),
        [("c", .mul (z C "mb") (z C "N")), ("w", z C "N")]⟩) (z C "N")))]

def addSV (o : Size) : Node :=
  .loop "w" (z C "mb") (accum C (.const 1) (refK .Rr (pairIdx C o "w" "c"))
    (refK .sv ⟨.const 0, [("w", z C "N")]⟩))

def addDigits (src v : String) (o : Size) : Node :=
  .loop "c" (z C "C2") (.seq [
    .call ⟨VecMat, VecMat.tm⟩ [z C "G4", z C "mb", z C "N", z C "K"]
      [refK .VA, refK .Zm
        ⟨.mul (.mul (.add (z C src) (.mul (.var v) (z C "CD"))) (z C "mb")) (z C "N"),
          [("c", .mul (.mul (z C "G4") (z C "mb")) (z C "N"))]⟩] [refK .sv],
    addSV C o])

def addZ : Node :=
  .loop "c" (z C "C2") (.seq [
    mm C (z C "mb") (.const 1) (.const 1)
      (refK .Zm ⟨.mul (.mul (.mul (.var "i") (z C "C2")) (z C "mb")) (z C "N"),
        [("c", .mul (z C "mb") (z C "N"))]⟩)
      (refK .mu) (refK .sv),
    addSV C (.const 0)])

def monomial (src : String) (dst : KB) : Node :=
  .call ⟨MonoMul, MonoMul.tm⟩ [z C "N", z C "K", z C "b", .const 1]
    [⟨src, ⟨.var "i", []⟩⟩] [refK dst]

def coefCall : Node :=
  .call ⟨LutCoefs, LutCoefs.tm⟩ [z C "N", z C "K", z C "b", z C "b"]
    [⟨"r.tab", ⟨.mul (.var "i") (z C "W"), []⟩⟩, ⟨"r.mode", ⟨.var "i", []⟩⟩] [refK .coef]

def mulStart : List Node :=
  [gi C .Acur .VA, mulDigit C "oAin" "i" .Ar,
   .copy (refK .Cm) (refK .mpk (atBase C "oa" "i" "C2")) (.mul (z C "C2") (z C "N")),
   .copy (refK .Cm (addr C (z C "C2"))) (refK .ct (atBase C "ccb" "i" "C2"))
     (.mul (z C "C2") (z C "N")),
   gi C .Cm .VC, matProd C (z C "nL") (refK .R) (refK .VC) (refK .Rr)]

def mulSeg : List Node :=
  mulStart C ++ [addDigits C "oIn" "i" (.const 0), monomial C "r.zst" .mu, addZ C,
    monomial C "r.ust" .mu2, coefCall C]

def expT : Size := .pow2 (.var "t")

def nextBlock (d : String) : Size := .mul (.add expT (.var "j")) (z C d)

def fwd : Size := .mul (.const 2) (.var "t")

def invK : Size := .add fwd (.const 1)

def helper (d : String) (k : Size) : Index :=
  addr C (.add (z C d) (.mul k (z C (if d = "oH" then "M4" else "C2"))))

def autPKSeg : List Node :=
  [auto C (z C "M4") expT (refK .Ar (block C "j" "M4")) .Ak,
   gi C .Ak .VA, mulDigit C "oAaut" "t" .Mid, gi C .Mid .VM,
   matProd C (.const 2) (refK .mpk (helper C "oH" fwd)) (refK .VM)
     (refK .Ar (addr C (nextBlock C "M4")))]

def rot (d : Size) (src dst : Index) : Node :=
  .call ⟨RotBlocks, RotBlocks.tm⟩ [z C "W", .mul d (z C "N"), z C "K", expT, .const 0]
    [refK .Rr src] [refK .Rp dst]

def etaBase : Size := .mul (z C "W") (z C "mb")

def permSeg : List Node :=
  let q := Size.mul (etaBase C) (z C "C2")
  [rot C (.mul (z C "mb") (z C "C2")) (block C "j" "nR") origin,
   rot C (.mul (.mul (z C "J2") (z C "C2")) (z C "C2"))
     (addr C (.add (.mul (.var "j") (z C "nR")) q)) (addr C q),
   auto C (z C "nR") expT (refK .Rp) .Rp]

def gcSeg : List Node :=
  [auto C (z C "M4") expT (refK .mpk (helper C "oH" invK)) .Gc,
   auto C (z C "C2") expT (refK .ct (helper C "ch" invK)) .g2,
   .call ⟨RSub, RSub.tm⟩ [z C "C2", z C "N", z C "K"]
     [refK .Gc (addr C (z C "C2")), refK .g2] [refK .Gc (addr C (z C "C2"))],
   gi C .Gc .VC,
   matProd C (z C "nL") (refK .Rp) (refK .VC) (refK .Rr (addr C (nextBlock C "nR")))]

def simBase (r : Size) : Size :=
  .mul (.add (nextBlock C "nR") (.mul r (z C "C2"))) (z C "N")

def betaBase : Size := simBase C (.mul expT (z C "mb"))

def etaRow (p : Size) : Size := .add (etaBase C) (.mul p (z C "C2"))

def addInv : Node :=
  let r := etaRow C (.add (.add (.mul expT (z C "J2")) fwd) (.const 1))
  .loop "c" (z C "C2") (accum C (.const 1)
    (refK .Rr ⟨simBase C r, [("c", .mul (.add (z C "C2") (.const 1)) (z C "N"))]⟩)
    (refK .mj))

def addFwd : Node :=
  .loop "c" (z C "C2") (.loop "d" (z C "C2") (accum C (.const 1)
    (refK .Rr (pairIdx C (simBase C (etaRow C fwd)) "c" "d"))
    (refK .VM (pairIdx C (.const 0) "d" "c"))))

def autTail : List Node :=
  [addDigits C "oAu" "t" (betaBase C),
   auto C (.const 1) (.var "j") (refK .mu2) .mj,
   auto C (.const 1) expT (refK .mj) .mj,
   addInv C, addFwd C]

def autSeg : List Node := permSeg C ++ gcSeg C ++ autTail C

def rounds : Node :=
  .loop "t" (z C "b") (.loop "j" expT (.seq [.seq (autPKSeg C), .seq (autSeg C)]))

def scale (b : KB) (dst : Index) : Node :=
  .call ⟨ScaleG, ScaleG.tm⟩ [.const 1, z C "N", z C "K"]
    [refK .coef (addr C (.var "j")), refK b] [refK .aG dst]

def lutPKSeg : List Node :=
  [scale C .e10 origin, scale C .e01 (addr C (z C "C2")), gi C .aG .VG,
   matProd C (.const 2) (refK .Ar (block C "j" "M4")) (refK .VG) (refK .tA),
   accum C (z C "M4") (refK .Acur) (refK .tA)]

def lutRSeg : List Node :=
  [matProd C (z C "nL") (refK .Rr (block C "j" "nR")) (refK .VG) (refK .tR),
   accum C (z C "nR") (refK .R) (refK .tR)]

def lutSeg : List Node :=
  [.copy (refK .Acur) (refK .zero) (.mul (z C "M4") (z C "N")),
   .call ⟨Mask, Mask.tm⟩ [.mul (z C "nR") (z C "N"), z C "K"]
      [⟨"r.zbit", origin⟩, refK .R] [refK .R],
   .loop "j" (z C "W") (.seq [.seq (lutPKSeg C), .seq (lutRSeg C)])]

def body : List Node := mulSeg C ++ rounds C :: lutSeg C

theorem simSeg_eq : simSeg C = initial C ++ [.loop "i" (z C "kk") (.seq (body C))] := rfl

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
