import PE.ExpLUT.Practical.IR.WordFactor

/-! Every published word is the PEIR scaled factor. The proof reads the actual successful memory and never takes a candidate factor as input. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

variable {x : Square} {n : ℕ} {F : IntegerLDL.Factors n}

theorem Columns.root (h : Columns (pivots x n) 0 F) (c : Complete n x) (i : Fin n) :
    0 < F.D i ∧ (rootAt (pivots x n) i).bad = false ∧
    (rootAt (pivots x n) i).num = IntegerLDL.roots 64 F i := by
  have m := h.diag i
  rw [Nat.zero_add] at m
  have p := (c i.val i.isLt).positive
  rw [← freeze_diag i.isLt] at p
  exact positive_value m p

theorem scale_real (z : ℤ) : IntegerLDL.scale 64 ⟨2^64,0⟩ z = ⟨z,0⟩ := by
  simp only [IntegerLDL.scale,FixedPoint.mul,zero_mul,Int.zero_tdiv]
  rw [mul_comm,Int.mul_tdiv_cancel _ (show (2:ℤ)^64 ≠ 0 by decide)]

theorem Columns.scaled (h : Columns (pivots x n) 0 F) (c : Success n x) (i j : Fin n) :
    (resultMatrix n x i j).valid ∧ numbers (resultMatrix n x i j) = IntegerLDL.scaled 64 F j i := by
  obtain ⟨_,ok,ex⟩ := h.root c.1 j
  rcases lt_trichotomy i j with lt|eq|gt
  · rw [resultMatrix,scaledAt,ite_eq_left (Fin.lt_def.mp lt),IntegerLDL.scaled,h.above _ _ lt]
    exact ⟨rfl,by simp only [IntegerLDL.scale,FixedPoint.mul,zero_mul,Int.zero_tdiv]; rfl⟩
  · subst i
    rw [resultMatrix,scaledAt,ite_eq_right (lt_irrefl _),ite_eq_left rfl,IntegerLDL.scaled,
      h.unit,scale_real]
    constructor
    · simp only [C.valid,ok]; rfl
    · simp only [numbers,ex]; rfl
  · have l := h.below _ _ gt
    rw [Nat.zero_add,Nat.zero_add] at l
    have z := c.2 j j.isLt i gt i.isLt
    refine ⟨z,?_⟩
    rw [resultMatrix,scaledAt,ite_eq_right (not_lt_of_ge (Fin.le_iff_val_le_val.mp gt.le)),
      ite_eq_right (show i.val ≠ j.val from (Fin.lt_def.mp gt).ne')]
    rw [scaledAt,ite_eq_right (not_lt_of_ge (Fin.le_iff_val_le_val.mp gt.le)),
      ite_eq_right (show i.val ≠ j.val from (Fin.lt_def.mp gt).ne')] at z
    exact (l.scale (d:=↑(IntegerLDL.roots 64 F j)) (q:=rootAt (pivots x n) j)
      (fun _ => ex)).exact z

/-- A successful run of the actual in-place instructions produces
the full factor, including the cleared upper entries, with the same
column-major interpretation as the integer PEIR evaluator. -/
theorem compiled {m : _root_.ExpLUT.LDL.Matrix} {A : IntegerLDL.Mat n}
    (plan : ExpLUTIR.Micro.Elimination n) (buf : Stores n m x) (t : Tail x 0 A)
    (ok : (value (_root_.ExpLUT.LDL.compile plan m)).ok) (i j : Fin n) :
    let w := (value (_root_.ExpLUT.LDL.compile plan m)).matrix (i.val*n+j.val)
    w.valid ∧ numbers w = IntegerLDL.scaled 64 (Sampler.eliminate 64 plan A) j i := by
  dsimp only
  have run := compiled_result (p:=plan) buf
  rw [run.result ok i i.isLt j j.isLt]
  exact (t.eliminate plan).scaled (run.status.mp ok) i j

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
