import PE.ExpLUT.Practical.IR.Pipeline
import PE.ExpLUT.Practical.IR.Isolation

/-! Recursive elimination, butterfly levels and transform endpoints for the sublanguage. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Sampler
open ExpLUTIR.Micro

open FastTransform

/-- One explicit column division and Hermitian trailing update per
pivot. No matrix, candidate factor, or residual certificate is an
extra input. The quantization happens inside the recurrence. -/
def eliminate (f : ℕ) : {n : ℕ} → Elimination n → IntegerLDL.Mat n → IntegerLDL.Factors n
  | 0, .done, _ => ⟨Fin.elim0, Fin.elim0⟩
  | n+1, .pivot rest, A =>
    let d := (A 0 0).re
    let l : IntegerLDL.Vec (n+1) :=
      Fin.cons ⟨2^f,0⟩ fun i => IntegerLDL.divide f (A i.succ 0) d
    let cell (i j : Fin n) := IntegerLDL.sub (A i.succ j.succ)
      (IntegerLDL.times f (IntegerLDL.scale f (l i.succ) d) (IntegerLDL.adj (l j.succ)))
    let tail : IntegerLDL.Mat n := fun i j =>
      if i = j then ⟨(cell i j).re,0⟩ else if j < i then cell i j else IntegerLDL.adj (cell j i)
    let F := eliminate f rest tail
    ⟨Fin.cons d F.D,Fin.cons l fun i => Fin.cons ⟨0,0⟩ (F.L i)⟩

theorem eliminate_eq (f : ℕ) {n : ℕ} (plan : Elimination n) (A : IntegerLDL.Mat n) :
    eliminate f plan A = IntegerLDL.factor f A := by
  induction plan with
  | done => rfl
  | pivot rest ih =>
    rw [eliminate,IntegerLDL.factor,ih]
    rfl

theorem numerical (f : ℕ) {n : ℕ} (plan : Elimination n) (A : IntegerLDL.Mat n) :
    IntegerLDL.factors f (eliminate f plan A) = LDL.factor f (IntegerLDL.matrix f A) := by
  rw [eliminate_eq,IntegerLDL.factor_eq]

def direct (f : ℕ) : {n : ℕ} → Elimination n → LDL.Mat n → LDL.Factors n
  | 0,.done,_ => ⟨Fin.elim0,Fin.elim0⟩
  | _+1,.pivot rest,A =>
    LDL.prepend (LDL.column f A) (LDL.pivot A) (direct f rest (LDL.trailing f A))

theorem direct_eq (f : ℕ) {n : ℕ} (plan : Elimination n) (A : LDL.Mat n) :
    direct f plan A = LDL.factor f A := by
  induction plan with
  | done => rfl
  | pivot rest ih => rw [direct,LDL.factor,ih]

/-- At every level the lower and upper subproblem share the same
root table. Each component multiplication truncates at 64 bits. -/
def butterfly (n : ℕ) (r data : Words) : {d : ℕ} → Transform d → ℕ → ℕ → WordC
  | 0,.leaf,base,_ => data base
  | d+1,.split child,base,j =>
    let k := j % 2^d
    let l := butterfly n r data child base k
    let t := butterfly n r data child (base+2^d) k
    let u := cmul t (r (k*(2*n/2^(d+1))))
    if j < 2^d then plusC l u else IntegerLDL.sub l u

theorem butterfly_eq (n : ℕ) (r data : Words) {d : ℕ} (t : Transform d) :
    butterfly n r data t = rawStages n r data d := by
  induction t with
  | leaf => rfl
  | split child ih =>
    funext base j
    rw [butterfly,rawStages,ih]

def forward {n : ℕ} (d : ℕ) (x : Fin n → WordC) (j : Fin n) :=
  let r := rawRoots n d
  let a := fun i => cmul (rawRead x (rev (d+1) i)) (r (rev (d+1) i))
  butterfly n r a (ExpLUTIR.Micro.radix (d+1)) 0 j

def inverse {n : ℕ} (d : ℕ) (x : Fin n → WordC) (j : Fin n) :=
  let r := fun i => IntegerLDL.adj (rawRoots n d i)
  let a := fun i => rawRead x (rev (d+1) i)
  let v := cmul (butterfly n r a (ExpLUTIR.Micro.radix (d+1)) 0 j) (r j)
  IntegerLDL.divide 64 v (↑n * rawOne)

theorem forward_eq {n : ℕ} (d : ℕ) (x : Fin n → WordC) : forward d x = rawForward d x := by
  funext j
  simp only [forward,rawForward,butterfly_eq]

theorem inverse_eq {n : ℕ} (d : ℕ) (x : Fin n → WordC) : inverse d x = rawInverse d x := by
  funext j
  simp only [inverse,rawInverse,rawBefore,butterfly_eq]
end Sampler

end
end AdvancedEncryption.ExpLUT.Practical.IR
