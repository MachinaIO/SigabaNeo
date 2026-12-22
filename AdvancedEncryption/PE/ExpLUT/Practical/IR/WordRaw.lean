import PE.ExpLUT.Practical.IR.WordRoots

/-! Canonical signed words and local range facts for initial scale arithmetic. -/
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

open FixedPoint FastTransform

def readWord (b : List (Fin 256)) : Q :=
  ⟨FastWords.load8 b 0,FastWords.load8 b 8,false,false⟩

theorem lift_loaded (b : List (Fin 256)) : Lift (readWord b) (FastWords.loadQ b) := by
  intro _
  refine ⟨rfl,?_⟩
  simp [readWord,Q.num,Q.abs,FastWords.loadQ,FastWords.Q.raw,FastWords.Q.make,
    FastWords.Q.val,FixedPoint.Limbs.signed,FixedPoint.Limbs.Pair.val,
    FixedPoint.Limbs.radix,_root_.ExpLUT.LDL.radix,add_comm,mul_comm]

theorem canonical_over (x y : Q) : Canon (computeQ .divide x y) := by
  rw [computeQ]
  split
  · intro h
    exact False.elim ((show (Q.raw (radixQ*radixQ-1) (x.neg ^^ y.neg) true).abs ≠ 0 by
      change (Q.raw (radixQ*radixQ-1) false true).abs ≠ 0
      decide) h)
  exact canonical_checked _ _

def Fits (a : ℤ) := a.natAbs < radixQ*radixQ

def Good (x : Q) (a : ℤ) := x.bad = false ∧ x.num = a

variable {x y : Q} {a b : ℤ}

theorem Good.encode (h : Good x a) (c : Canon x) (e : Fits a) : x = fromInt a := by
  have good : (fromInt a).bad = false := Bool.or_eq_false_iff.mpr
    ⟨rfl,decide_eq_false (not_le_of_gt e)⟩
  exact equal_canonical c (canonical_checked _ _) (h.2.trans ((fromInt_scalar a) good).symm)
    (h.1.trans good.symm)

theorem fromInt_good (e : Fits a) : Good (fromInt a) a := by
  have clear : (fromInt a).bad = false := Bool.or_eq_false_iff.mpr
    ⟨rfl,decide_eq_false (not_le_of_gt e)⟩
  exact ⟨clear,fromInt_scalar a clear⟩

theorem Good.neg (h : Good x a) : Good x.negate (-a) :=
  ⟨h.1,(Scalar.neg (x:=x) (a:=a) fun _ => h.2) h.1⟩

theorem Good.positive (h : Good x a) (p : 0 < a) : x.positive := by
  rw [← h.2,Q.num] at p
  simp only [Q.positive,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  refine ⟨⟨h.1,?_⟩,?_⟩ <;> split at p <;> first | omega | simp_all

theorem Good.mul (h : Good x a) (k : Good y b) (e : Fits (FixedPoint.mul 64 a b)) :
    Good (computeQ .times x y) (FixedPoint.mul 64 a b) := by
  rw [computeQ,h.1,k.1,h.2,k.2]
  exact fromInt_good e

theorem Good.minus (h : Good x a) (k : Good y b) (e : Fits (a-b)) :
    Good (computeQ .minus x y) (a-b) := by
  rw [computeQ,h.1,k.1,h.2,k.2]
  exact fromInt_good e

theorem Good.plus (h : Good x a) (k : Good y b) (e : Fits (a+b)) :
    Good (computeQ .plus x y) (a+b) := by
  rw [computeQ,h.1,k.1,h.2,k.2]
  exact fromInt_good e

theorem Good.divide (h : Good x a) (k : Good y b) (nz : b ≠ 0)
    (e : Fits (FixedPoint.div 64 a b)) :
    Good (computeQ .divide x y) (FixedPoint.div 64 a b) := by
  have ne : y.abs ≠ 0 := by rw [← abs_num,k.2]; omega
  rw [computeQ,ite_eq_right ne,h.1,k.1,h.2,k.2]
  exact fromInt_good e

theorem Good.root (h : Good x a) (p : 0 < a) :
    Good (computeQ .root x zero) (FixedPoint.sqrtRaw 64 a.toNat) :=
  (positive_value (x:=x) (a:=a) (fun _ => h.2) (h.positive p)).2

theorem Good.read {bytes : List (Fin 256)} (v : FastWords.validBytes bytes a) :
    Good (readWord bytes) a := by
  have g := FastWords.load_good v
  have x := lift_loaded bytes g.clean
  exact ⟨x.1,x.2.trans g.val⟩

theorem fits_pos (e : 0 < a ∧ a < 2^128) : Fits a := by
  unfold Fits radixQ _root_.ExpLUT.LDL.radix
  omega

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
