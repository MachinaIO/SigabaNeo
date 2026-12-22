import PE.ExpLUT.Practical.CircuitFast.Root

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast.Emit
open Std Std.Tactic.BVDecide
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
variable {m n d w : ℕ}
open FastTransform
variable (σ : BVExpr.Assignment)

abbrev Matrix (n : ℕ) := Fin n → Fin n → Pair

def matrix (x : Matrix n) : IntegerLDL.Mat n := fun i j => Pair.read σ (x i j)

def column (x : Matrix (n+1)) : Fin (n+1) → Pair :=
  Fin.cons (.constant ⟨2^64,0⟩) (fun i => (x i.succ 0).divide (x 0 0).re)

def herm (x : Matrix n) : Matrix n := fun i j =>
  if i = j then Pair.real (x i j).re else if j < i then x i j else (x j i).adj

def trailing (x : Matrix (n+1)) : Matrix n :=
  let l := column x
  herm fun i j => (x i.succ j.succ).minus
    (((l i.succ).scale (x 0 0).re).times (l j.succ).adj)

theorem column_ok (x : Matrix (n+1)) : readVec σ (column x) = IntegerLDL.column 64 (matrix σ x) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [column,readVec,IntegerLDL.column,Pair.constant_ok]
  | succ i =>
    simp only [column,readVec,IntegerLDL.column,Fin.cons_succ,Pair.divide_ok]
    rfl

theorem herm_ok (x : Matrix n) (i j : Fin n) :
    matrix σ (herm x) i j = if i = j then ⟨(matrix σ x i j).re,0⟩ else
      if j < i then matrix σ x i j else IntegerLDL.adj (matrix σ x j i) := by
  simp only [matrix,herm,apply_ite (Pair.read σ),Pair.real_ok,Pair.adj_ok]
  rfl

theorem trailing_ok (x : Matrix (n+1)) :
    matrix σ (trailing x) = IntegerLDL.trailing 64 (matrix σ x) := by
  funext i j
  rw [trailing,herm_ok]
  simp only [IntegerLDL.trailing,← column_ok,matrix,readVec,Pair.minus_ok,Pair.times_ok,Pair.scale_ok,Pair.adj_ok]
  rfl

structure Factor (n : ℕ) where
  D : Fin n → ZExpr
  L : Matrix n

def factor : {n : ℕ} → Matrix n → Factor n
  | 0,_ => ⟨Fin.elim0,Fin.elim0⟩
  | _+1,x =>
    let y := factor (trailing x)
    ⟨Fin.cons (x 0 0).re y.D,Fin.cons (column x) (fun i => Fin.cons (.constant ⟨0,0⟩) (y.L i))⟩

def readFactor (x : Factor n) : IntegerLDL.Factors n :=
  ⟨fun i => (x.D i).value σ,matrix σ x.L⟩

theorem factor_ok (x : Matrix n) :
    readFactor σ (factor x) = IntegerLDL.factor 64 (matrix σ x) := by
  induction n with
  | zero =>
    simp only [factor,IntegerLDL.factor,readFactor,IntegerLDL.Factors.mk.injEq]
    exact ⟨funext fun i => Fin.elim0 i,funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [factor,IntegerLDL.factor,← trailing_ok,← ih]
    simp only [readFactor,IntegerLDL.Factors.mk.injEq]
    constructor
    · funext i
      cases i using Fin.cases <;> simp [matrix,Pair.read]
    funext i j
    cases i using Fin.cases with
    | zero =>
      simp only [matrix,Fin.cons_zero,← column_ok]
      rfl
    | succ i =>
      cases j using Fin.cases <;> simp [matrix,Pair.constant_ok]

def scaled (x : Factor n) (i j : Fin n) : Pair := (x.L i j).scale (x.D i).root
theorem scaled_ok (x : Factor n) (i j : Fin n) :
    Pair.read σ (scaled x i j) = IntegerLDL.scaled 64 (readFactor σ x) i j := by
  rw [scaled,Pair.scale_ok,ZExpr.root_ok]
  rfl

end
end ExpLUTSaved.KeyNet.Fast.Emit
