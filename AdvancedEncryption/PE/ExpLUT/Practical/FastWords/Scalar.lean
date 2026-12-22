import PE.ExpLUT.Practical.FastWords.Divide

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

open FixedPoint.Limbs
open scoped Classical

/-- A flag is represented by the proposition that the bit is set. -/
structure Q where
  mag : Mag
  neg : Bool
  bad : Prop

def Q.make (a : Mag) (neg : Bool) (bad : Prop) : Q :=
  ⟨a,if a.val = 0 then false else neg,bad⟩

def Q.raw (hi lo : U) (s : Bool) := Q.make ⟨lo,hi⟩ s False
def Q.int (z : ℤ) := Q.raw (limb z.natAbs) 0 (decide (z < 0))
def Q.positive (x : Q) := ¬x.bad ∧ x.neg = false ∧ x.mag.val ≠ 0
def Q.val (x : Q) := signed x.neg x.mag
def Q.flip (x : Q) := Q.make x.mag (!x.neg) x.bad
def Q.plus (x y : Q) : Q :=
  if x.neg = y.neg then
    let z := (add x.mag y.mag).1
    Q.make z x.neg (x.bad ∨ y.bad ∨ less z x.mag)
  else if less x.mag y.mag then Q.make (sub y.mag x.mag).1 y.neg (x.bad ∨ y.bad)
  else Q.make (sub x.mag y.mag).1 x.neg (x.bad ∨ y.bad)
def Q.minus (x y : Q) := x.plus y.flip
def Q.times (x y : Q) : Q :=
  let z := middle x.mag y.mag
  Q.make z.1 (x.neg != y.neg) (x.bad ∨ y.bad ∨ z.2)
def Q.over (x y : Q) : Q :=
  let z := division x.mag y.mag
  Q.make z.out (x.neg != y.neg) (x.bad ∨ y.bad ∨ y.mag.val = 0 ∨ z.bad)
def Q.sqrt (x : Q) : Q := ⟨rootMag x.mag,false,x.bad ∨ x.neg = true⟩

def FitsZ (z : ℤ) := z.natAbs < limit

structure Good (x : Q) (z : ℤ) : Prop where
  clean : ¬ x.bad
  sign : x.mag.val = 0 → x.neg = false
  val : x.val = z

variable {x y : Q} {a b : ℤ}

theorem Good.mag (h : Good x a) : x.mag.val = a.natAbs := by
  rw [← h.val,Q.val,signed]
  split <;> simp

theorem Good.pos (h : Good x a) (ha : 0 < a) : x.positive := by
  refine ⟨h.clean,?_,by rw [h.mag];omega⟩
  have hh := h.val
  rw [Q.val,signed] at hh
  split at hh
  · omega
  · exact Bool.eq_false_iff.mpr (by assumption)

theorem Good.clear (h : Good x a) (ha : 0 ≤ a) : x.neg = false := by
  rcases ha.eq_or_lt with eq|lt
  · exact h.sign (by rw [h.mag,← eq];rfl)
  exact (h.pos lt).2.1

theorem make_good (t : Mag) (s : Bool) {err : Prop} (h : ¬err) :
    Good (Q.make t s err) (signed s t) := by
  refine ⟨h,fun e => ite_eq_left e,?_⟩
  by_cases e : t.val = 0
  · simp [Q.val,Q.make,signed,e]
  · simp [Q.val,Q.make,e]

theorem int_good (ha : a.natAbs < R) : Good (Q.int a) (a * rawOne) := by
  unfold Q.int Q.raw
  have e : signed (decide (a < 0)) ⟨0,limb a.natAbs⟩ = a * rawOne := by
    simp only [signed,decide_eq_true_eq,FixedPoint.Limbs.Pair.val,Fin.val_zero,zero_add,limb,
      Nat.mod_eq_of_lt ha,rawOne,FixedPoint.Limbs.radix]
    split <;> omega
  rw [← e]
  exact make_good _ _ id

theorem Good.flip (h : Good x a) : Good x.flip (-a) := by
  have eq : signed (!x.neg) x.mag = -a := by
    rw [← h.val,Q.val]
    cases x.neg <;> simp [signed]
  rw [← eq]
  exact make_good _ _ h.clean

theorem Good.plus (hx : Good x a) (hy : Good y b) (h : FitsZ (a+b)) :
    Good (x.plus y) (a+b) := by
  rw [← hx.val,← hy.val,Q.val,Q.val,← signedAdd_spec] at h ⊢
  unfold FitsZ signedAdd at h
  unfold Q.plus signedAdd
  by_cases eq : x.neg = y.neg
  · rw [ite_eq_left eq] at h
    have hh : x.mag.val + y.mag.val < limit := by
      rw [withSign,sumMag,add_spec] at h
      split at h <;> simpa only [Int.natAbs_neg,Int.natAbs_natCast] using h
    have e : sumMag x.mag y.mag = (add x.mag y.mag).1.val := by
      rw [sumMag,add_spec]
      have he := add_spec x.mag y.mag
      unfold limit R FixedPoint.Limbs.radix at *
      omega
    rw [ite_eq_left eq,ite_eq_left eq,e]
    exact make_good _ _ (by simp only [add_overflow];exact not_or.mpr ⟨hx.clean,not_or.mpr ⟨hy.clean,not_le.mpr hh⟩⟩)
  rw [ite_eq_right eq,ite_eq_right eq,less_iff]
  by_cases he : y.mag.val ≤ x.mag.val
  · rw [ite_eq_left he,ite_eq_right (not_lt.mpr he)]
    exact make_good _ _ (not_or.mpr ⟨hx.clean,hy.clean⟩)
  rw [ite_eq_right he,ite_eq_left (lt_of_not_ge he)]
  exact make_good _ _ (not_or.mpr ⟨hx.clean,hy.clean⟩)

theorem Good.minus (hx : Good x a) (hy : Good y b) (h : FitsZ (a-b)) :
    Good (x.minus y) (a-b) := by
  rw [sub_eq_add_neg] at h ⊢
  exact hx.plus hy.flip h

theorem Good.times (hx : Good x a) (hy : Good y b) (h : FitsZ (mul 64 a b)) :
    Good (x.times y) (mul 64 a b) := by
  rw [← hx.val,← hy.val,Q.val,Q.val] at h ⊢
  have hs : ¬ (middle x.mag y.mag).2 := by
    rw [(middle_spec _ _).1]
    apply not_le.mpr
    rw [FitsZ,← signedMul_spec,signedMul,product_spec,withSign] at h
    split at h <;> simpa only [Int.natAbs_neg,Int.natAbs_natCast] using h
  rw [← middle_signed _ _ _ _ hs]
  exact make_good _ _ (not_or.mpr ⟨hx.clean,not_or.mpr ⟨hy.clean,hs⟩⟩)

theorem Good.over (hx : Good x a) (hy : Good y b) (hb : b ≠ 0) (h : FitsZ (FixedPoint.div 64 a b)) :
    Good (x.over y) (FixedPoint.div 64 a b) := by
  have hd : 0 < y.mag.val := by rw [hy.mag];omega
  rw [← hx.val,← hy.val,Q.val,Q.val,← signedDiv_spec _ _ _ _ _ hd,signedDiv] at h ⊢
  have hh : (quotient y.mag.val 192 (x.mag.val*R)).1 < limit := by
    rw [FitsZ,withSign] at h
    split at h <;> simpa only [Int.natAbs_neg,Int.natAbs_natCast] using h
  obtain ⟨ho,_,hf⟩ := division_spec x.mag y.mag hd
  have ok : ¬(x.bad ∨ y.bad ∨ y.mag.val = 0 ∨ (division x.mag y.mag).bad) :=
    not_or.mpr ⟨hx.clean,not_or.mpr ⟨hy.clean,not_or.mpr ⟨hd.ne',mt hf.mp (not_le.mpr hh)⟩⟩⟩
  rw [Nat.mod_eq_of_lt hh] at ho
  change Good _ (withSign _ (quotient y.mag.val 192 (x.mag.val*R)).1)
  rw [← ho]
  exact make_good _ _ ok

theorem Good.sqrt (hx : Good x a) (ha : 0 ≤ a) :
    Good x.sqrt (sqrtRaw 64 a.toNat) := by
  refine ⟨by simp [Q.sqrt,hx.clean,hx.clear ha],fun _ => rfl,?_⟩
  simp [Q.sqrt,Q.val,signed,rootMag_spec,hx.mag,show a.natAbs = a.toNat by omega]

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
