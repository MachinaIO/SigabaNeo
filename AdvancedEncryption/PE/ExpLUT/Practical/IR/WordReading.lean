import PE.ExpLUT.Practical.IR.Panel
import PE.ExpLUT.Practical.IR.WordBatch

/-! Semantic values for the direct word program with sticky errors excluded by arithmetic bounds. -/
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


open FixedPoint.Limbs
open scoped ComplexConjugate

/-- Relate signed machine words to decoded reals through the existing
two-limb semantics, retaining the clean flag. -/
def Represents (q : Q) (a : ℝ) := ∃ w, Lift q w ∧ FastWords.Rep w a
def Reads (z : C) (a : ℂ) := ∃ w, Twins z w ∧ FastWords.Rel w a

variable {q : Q} {z w : C} {a b : ℂ} {r : ℝ}

theorem clear_num (q : Q) (e : q.bad = false) : Represents q (decode 64 q.num) := by
  let x : FastWords.Q := FastWords.Q.raw q.h q.l q.neg
  have g : FastWords.Good x q.num := by
    have h := FastWords.make_good (⟨q.l,q.h⟩ : FastWords.Mag) q.neg (by decide : ¬False)
    have eq : signed q.neg (⟨q.l,q.h⟩ : FastWords.Mag) = q.num := by
      simp [Q.num,Q.abs,signed,Pair.val,FixedPoint.Limbs.radix,_root_.ExpLUT.LDL.radix,
        Nat.add_comm,Nat.mul_comm]
    rw [eq] at h
    exact h
  exact ⟨x,fun _ => ⟨e,g.val.symm⟩,_,g,rfl⟩

theorem Represents.int {x : ℤ} (h : x.natAbs < FastWords.R) : Represents (Q.integer x) x :=
  ⟨_,lift_int h,FastWords.repInt h⟩

theorem Represents.real (h : Represents q r) : q.bad = false ∧ decode 64 q.num = r := by
  obtain ⟨w,t,l⟩ := h
  exact ⟨(t l.clean).1,by rw [(t l.clean).2,l.value]⟩

theorem Represents.from {x : ℤ} (h : |decode 64 x| < 2^64) :
    Represents (fromInt x) (decode 64 x) := by
  have b : (fromInt x).bad = false :=
    Bool.or_eq_false_iff.mpr ⟨rfl,decide_eq_false (not_le_of_gt (FastWords.fits h))⟩
  have e := clear_num _ b
  rwa [fromInt,(checked_value (a:=x) (s:=false) b).2.2] at e

theorem Reads.clear (h : Reads z a) : z.valid ∧ readC (numbers z) = a := by
  obtain ⟨v,t,e⟩ := h
  have u := Represents.real (q:=z.re) (r:=a.re) ⟨_,t.re,e.re⟩
  have w := Represents.real (q:=z.im) (r:=a.im) ⟨_,t.im,e.im⟩
  exact ⟨t.valid e.valid,Complex.ext u.2 w.2⟩

theorem Reads.of_clear (h : z.valid ∧ readC (numbers z) = a) : Reads z a := by
  obtain ⟨ok,rfl⟩ := h
  simp only [C.valid,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨u,x,r⟩ := clear_num _ ok.1
  obtain ⟨v,y,s⟩ := clear_num _ ok.2
  exact ⟨⟨u,v⟩,⟨x,y⟩,r,s⟩

theorem Reads.conjugate (h : Reads z a) : Reads z.conj (conj a) := by
  obtain ⟨v,t,e⟩ := h
  exact ⟨_,t.adj,e.star⟩

theorem Reads.sum (h : Reads z a) (u : Reads w b) (v : ‖a+b‖ < 2^64) :
    Reads (value (component .plus z w)) (a+b) := by
  obtain ⟨_,t,e⟩ := h
  obtain ⟨_,l,f⟩ := u
  exact ⟨_,t.plus l,e.plus f v⟩

theorem Reads.product (h : Reads z a) (u : Reads w b) (v : ‖a‖*‖b‖ ≤ 2^63) :
    Reads (value (_root_.ExpLUT.LDL.product z w)) (LDL.times 64 a b) := by
  obtain ⟨_,t,e⟩ := h
  obtain ⟨_,l,f⟩ := u
  exact ⟨_,t.product l,e.small f v⟩

theorem Reads.scale (h : Reads z a) (u : Represents q r) (v : ‖a‖*|r| < 2^64) :
    Reads (value (_root_.ExpLUT.LDL.scale .times z q)) (LDL.roundC 64 (a*r)) := by
  obtain ⟨_,t,e⟩ := h
  obtain ⟨_,l,f⟩ := u
  exact ⟨_,t.scale l,e.scale f v⟩

theorem read_zero : Reads czero 0 := ⟨_,twin_zero,FastWords.rel0⟩

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
