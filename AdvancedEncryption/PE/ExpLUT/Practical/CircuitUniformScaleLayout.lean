import PE.ExpLUT.Practical.CircuitUniformScaleDraw

/-! Only the eight small-width layouts and one per possible bit shift
are needed. The reciprocal is still supplied separately. Every position
of the GPV transcript can choose its own layout independently. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Calibrated
open ExpLUTSaved.CDT
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.Uniform.Moving
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m k r u v : ℕ} {x : S → ℤ} {i o : S → ℕ}
  {C : S → CDT.Params}

variable {b : ℕ} {c : S → List Bool}

def index (a : CDT.Params) := if a.sigma/U < 8 then a.sigma/U else 8 + shift a
def layout (j : ℕ) : CDT.Params :=
  ⟨0,(if j < 8 then j else 2^(j-8))*U,fun _ => 0⟩

theorem layout_shift (i : Fin (b+9)) : shift (layout i) ≤ b := by
  simp only [layout,shift,Nat.mul_div_cancel _ (by unfold U; decide : 0 < U)]
  split_ifs <;> first | omega | (rw [Nat.log2_two_pow]; omega)

theorem layout_same (a : CDT.Params) :
    shift (layout (index a)) = shift a ∧ half (layout (index a)) = half a := by
  by_cases e : a.sigma/U < 8
  · simp only [layout,index,shift,half,ite_eq_left e,Nat.mul_div_cancel _ (by unfold U; decide : 0 < U)]
    exact ⟨trivial,trivial⟩
  have l : 3 ≤ (a.sigma/U).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have f : ¬2^(a.sigma/U).log2 < 8 := not_lt.mpr (Nat.pow_le_pow_right (by decide) l : 2^3 ≤ _)
  simp only [layout,index,shift,half,ite_eq_right e,
    ite_eq_right (show ¬8+(a.sigma/U).log2 < 8 by omega),Nat.add_sub_cancel_left,
    Nat.mul_div_cancel _ (by unfold U; decide : 0 < U),ite_eq_right f,Nat.log2_two_pow,and_self]

def choose (a : CDT.Params) (j : ℕ) : CDT.Params :=
  if index a = j then a else Variable.withFactors (layout j) a.factors

theorem choose_layout (a : CDT.Params) (j : ℕ) :
    shift (choose a j) = shift (layout j) ∧ half (choose a j) = half (layout j) := by
  by_cases e : index a = j
  · rw [choose,ite_eq_left e,←e]
    exact ⟨(layout_same a).1.symm,(layout_same a).2.symm⟩
  rw [choose,ite_eq_right e]
  exact ⟨rfl,rfl⟩

structure Control (b : ℕ) (G : Ctx S) (C : S → CDT.Params) where
  bank : Variable.Bank G (fun t => (C t).factors)
  value : Word G (fun t => inv (C t))
  flag : ∀ j : Fin (b+9), Known G (fun t => decide (index (C t) = j.val))
  bounded : ∀ t, shift (C t) ≤ b

def Control.inc (d : Control b G C) (e : G ≼ₛ H) : Control b H C :=
  ⟨d.bank.inc e,fun i => (d.value i).inc e,fun j => (d.flag j).inc e,d.bounded⟩

theorem inv_lt (a : CDT.Params) : inv a < 2^129 :=
  (Nat.div_le_self _ _).trans_lt (by unfold U; decide)

def assign (d : Control b G C) (j : Fin (b+9)) :
    Σ H, Plan G H (129*3) ×' Data H (layout j) (fun t => choose (C t) j) := by
  have l : Fits (fun t => inv (C t)) 129 := fun _ => inv_lt _
  obtain ⟨H,p,w⟩ := mux (d.flag j) d.value (wc (inv (layout j))) l (fun _ => inv_lt _)
  refine ⟨_,p,?_,?_,fun t => (choose_layout _ _).1,fun t => (choose_layout _ _).2⟩
  · have e (t : S) : (choose (C t) j).factors = (C t).factors := by
      unfold choose
      split <;> rfl
    simp only [e]
    exact d.bank.inc p.sub
  convert w using 1
  funext t
  simp only [choose,decide_eq_true_eq]
  split <;> rfl

end ExpLUTSaved.Uniform.Calibrated
