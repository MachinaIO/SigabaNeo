import SigabaNeoStd.Circuit.Direct.Work.Ring
import SigabaNeoStd.Circuit.Direct.Work.Parser

/-!
# Exact NAND polynomials of ExpLUT

The variables are the sizes already defined by the circuit. In addition, p is the
number of remaining bits after the first bit of a K-bit adder, layers is κ - 1,
and rotations is the sum 1 + 2 + ... + 2^(b-1). Passing these explicitly allows
every polynomial to have natural coefficients. Copying, framing and other pure
routing are free on the installed schedules.
-/

namespace AdvancedCryptography.ExpLUT.Arch.NAND
open SigabaNeo.Circuit.Direct
variable {α : Type} [Add α] [Mul α] [∀ n : ℕ, OfNat α n]

def simCost (κ : α) (e : String → α) :=
  let sample := fun m => m * e "N" * Cost.canon (e "K")
  sample (e "BC") + sample (e "J2" * e "C2") + sample 1 + sample (κ * e "C2") +
    sample (e "C2") + sample (κ * e "CD") + sample (e "b" * e "CD")

def setupCost (κ : α) (e : String → α) (p : α) :=
  let n := e "N"
  let k := e "K"
  let sample := fun m => m * n * Cost.canon k
  sample (e "mb") + sample (e "BC") + sample (e "J2" * e "M4") +
    sample (κ * e "C2") + sample (e "M4") + sample (κ * e "AD") +
    sample (e "b" * e "AD") + sample 2 + Cost.monomial n k p 1 +
    Cost.scaleG 1 n k + Cost.vecMat (e "mb") k n k + Cost.ringSub (k*n) k p

def encCost (κ : α) (e : String → α) (p : α) :=
  let n := e "N"
  let k := e "K"
  let b := e "b"
  let c := e "C2"
  let d := e "CD"
  let g := e "G4"
  let field := fun m => Cost.field (e "Ein") (e "Wl") m true
  let cbd := fun m => Cost.cbd (m*n) k p 16 41 5
  let flood := fun m => Cost.flood (m*n) k (e "fl")
  let vec := fun m l => Cost.vecMat m l n k
  let add := fun m => Cost.ringAdd (m*n) k
  let sub := fun m => Cost.ringSub (m*n) k p
  let aut := fun m => Cost.aut m n k p
  let scale := fun m => Cost.scaleG m n k
  let branch := aut 1 + scale 1 + vec 2 c + sub c + add c
  let finish := 2*c*n * Cost.canon k + vec 2 d + scale g + sub d + add d
  field (e "Lmpk") + field (e "Lx") + field 1 + Cost.monomial n k p 1 +
    cbd 1 + cbd (e "BC") + cbd (e "J2" * c) + flood (b*d) + flood (κ*c) +
    flood (κ*d) + flood c + cbd 1 + vec 2 (e "BC") + add (e "BC") +
    b * (branch + branch) +
    b * (aut 1 + aut (e "M4") + aut c + sub c + finish) +
    κ * (Cost.monomial n k p 8 + scale 1 + vec 1 c + sub c + add c + finish) +
    vec 2 c + scale 1 + sub c + add c + vec 2 1 + add 1 + add 1

/-- One step of the public computation, with the ciphertext path when requested. -/
def stepCost (e : String → α) (p rotations : α) (ct : Bool) :=
  let n := e "N"
  let k := e "K"
  let c := e "C2"
  let m := e "M4"
  let g := e "G4"
  let mat := fun i j l => Cost.matMulT i j l n k
  let add := fun i => Cost.ringAdd (i*n) k
  let sub := fun i => Cost.ringSub (i*n) k p
  let aut := fun i => Cost.aut i n k p
  let split := 2*c*n * Cost.canon k
  let scale := Cost.scaleG 1 n k
  let pre := split + mat m g 1
  let preCT := mat c g 1 + split + mat c c 1 + add c
  let pkRound := aut m + split + mat m g 1 + split + mat 2 c c
  let ctRound := mat c c 1 + aut m + aut c + sub c + aut c + mat c g 1 + split +
    mat c c 1 + add c + add c
  let pkLut := scale + scale + split + mat 2 c c + add m
  let ctLut := mat c c 1 + add c
  pre + (if ct then preCT else 0) + Cost.lut n k p (e "W") (e "b") +
    rotations * (pkRound + (if ct then ctRound else 0)) +
    e "W" * (pkLut + (if ct then ctLut else 0))

def keyCost (κ : α) (e : String → α) (p layers rotations : α) :=
  let n := e "N"
  let k := e "K"
  let b := e "b"
  let w := e "W"
  let v := e "Wl"
  let c := e "C2"
  let j := e "J2"
  let m := e "mb"
  let d := w*j*c + c
  let box := fun i => Cost.box (i*n) k p (e "bxB")
  let test := fun i => Cost.inBox (i*n) k p
  let aut := fun i => Cost.aut i n k p
  let vec := fun i => Cost.vecMat i 1 n k
  let add := fun i => Cost.ringAdd (i*n) k
  let sub := Cost.ringSub (w*n) k p
  let rotate := w * Cost.matMulT 1 c 1 n k + sub
  Cost.field (e "Kin") v (e "Lmsk") true + Cost.field (e "Kin") v (e "Lt") false +
    Cost.table (e "Lt") v b w layers + 4 + 4 +
    Cost.monomial n k p 1 + Cost.scaleG 1 n k + κ * stepCost e p rotations false +
    w * box m + box d + w * (aut m + vec m + j * (aut c + vec c + add 1)) +
    b * (rotate + rotate) + vec c + add 1 + sub + w*n * Cost.canon k +
    w * (aut (e "Tn") + Cost.matMulT m k 1 n k + add m) +
    test d + w * (test m + 4) + (e "KC" * n * k)*2 + ((2*e "Lsk" + 1)*1)*2 + v*4

def decCost (κ : α) (e : String → α) (p layers rotations : α) :=
  let n := e "N"
  let k := e "K"
  let v := e "Wl"
  let c := e "C2"
  let m := e "BC"
  let field := Cost.field (e "Din") v
  let aut := fun i => Cost.aut i n k p
  let vec := fun i => Cost.vecMat i 1 n k
  let add := fun i => Cost.ringAdd (i*n) k
  let sub := fun i => Cost.ringSub (i*n) k p
  field (e "Lsk") true + field (e "Lt") false +
    Cost.table (e "Lt") v (e "b") (e "W") layers + 4 + 4 + field (e "Lct") true + 4 +
    Cost.monomial n k p 1 + Cost.scaleG 1 n k + κ * stepCost e p rotations true +
    e "W" * (sub m + aut m + vec m + add 1 +
      e "J2" * (sub c + aut c + add c + vec c + add 1)) +
    sub c + vec c + add 1 + sub 1 + sub 1 + Cost.decode k p + 2

end AdvancedCryptography.ExpLUT.Arch.NAND
