import PE.ExpLUT.Practical.IR.WordCache
import PE.ExpLUT.Practical.FastWords.InPlace

/-! A common clean-word relation for sign-magnitude PTX probes and the bitwise Q64.64 implementation. -/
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


/-- Status and value transfer from the limb implementation. A
downstream use may inspect a signed word only after its flag clears. -/
def Lift (q : Q) (x : FastWords.Q) := ¬ x.bad → q.bad = false ∧ q.num = x.val

variable {q r : Q} {x y : FastWords.Q}

theorem limb_bound (x : FastWords.Q) : x.val.natAbs < radixQ * radixQ := by
  simp only [FastWords.Q.val,signed]
  split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast] <;> exact x.mag.bound

theorem abs_num (q : Q) : q.num.natAbs = q.abs := by
  unfold Q.num; split <;> simp

theorem abs_val (x : FastWords.Q) : x.val.natAbs = x.mag.val := by
  unfold FastWords.Q.val signed; split <;> simp

theorem lift_checked (z : ℤ) (s : Bool) (x : FastWords.Q)
    (b : ¬x.bad → s = false ∧ x.val = z) : Lift (checked z s) x := by
  intro h
  obtain ⟨clear,rfl⟩ := b h
  have e : (checked x.val s).bad = false := by
    exact Bool.or_eq_false_iff.mpr ⟨clear,decide_eq_false (not_le_of_gt (limb_bound x))⟩
  exact ⟨e,(checked_value e).2.2⟩

theorem lift_good {a : ℤ} (h : FastWords.Good x a) :
    Lift (fromInt a) x := lift_checked _ _ _ fun _ => ⟨rfl,h.val⟩

theorem lift_int {a : ℤ} (ha : a.natAbs < FastWords.R) :
    Lift (Q.integer a) (FastWords.Q.int a) := lift_good (FastWords.int_good ha)

theorem lift_zero : Lift zero FastWords.q0 := by
  intro; exact ⟨rfl,rfl⟩

theorem lift_make (a : FastWords.Mag) (sgn : Bool) (err : Prop) (h : ¬err) :
    (FastWords.Q.make a sgn err).val = signed sgn a :=
  (FastWords.make_good a sgn h).val

theorem Lift.neg (l : Lift q x) : Lift q.negate x.flip := by
  intro h
  have hx : ¬x.bad := h
  obtain ⟨clear,eq⟩ := l hx
  refine ⟨clear,((self q).neg clear).trans ?_⟩
  rw [eq,FastWords.Q.flip,lift_make _ _ _ hx,FastWords.Q.val]
  cases x.neg <;> simp [signed]

theorem Lift.positive (l : Lift q x) (p : x.positive) : q.positive := by
  obtain ⟨clear,eq⟩ := l p.1
  have nz := p.2.2
  have pos : 0 < q.num := by
    rw [eq,FastWords.Q.val,signed,p.2.1,ite_eq_right (by decide)]
    omega
  have e : q.abs = x.mag.val := by rw [← abs_num,eq,abs_val]
  rw [Q.positive,clear,e]
  unfold Q.num at pos
  split at pos
  · omega
  · simp_all

theorem Lift.sqrt (l : Lift q x) (p : x.positive) :
    Lift (computeQ .root q zero) x.sqrt := by
  intro _
  obtain ⟨_,clear,val⟩ := positive_value (self _) (l.positive p)
  refine ⟨clear,val.trans ?_⟩
  rw [(l p.1).2]
  have pos : 0 < x.val := by
    rw [FastWords.Q.val,signed,p.2.1,ite_eq_right (by decide)]
    exact_mod_cast Nat.pos_of_ne_zero p.2.2
  have good : FastWords.Good x x.val := ⟨p.1,fun _ => p.2.1,rfl⟩
  exact (good.sqrt pos.le).val.symm

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
