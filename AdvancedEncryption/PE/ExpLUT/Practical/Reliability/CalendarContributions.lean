import PE.ExpLUT.Practical.Reliability.CalendarWindowOffsets
import PE.ExpLUT.Practical.Reliability.CalendarEvalRows

/-! Expand the actual KeyGen targets by the four suffix regions and the cyclic helper destination. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open PackedRing
set_option maxRecDepth 4000

theorem debit {α : Type} {k : ℕ} (P : α → PolyQ → Prop)
    (step : α → Fin k → α) (term : Fin k → PolyQ)
    (nextStep : ∀ z x, P z x → ∀ i, P (step z i) (x-term i))
    {z : α} {x : PolyQ} (h : P z x) :
    P ((List.finRange k).foldl step z) (x-∑ i, term i) := by
  have hg := sequential P step (fun i => -term i) (fun a b h i => by
    rw [← sub_eq_add_neg];exact nextStep _ _ h i) z x h
  rw [Finset.sum_neg_distrib,← sub_eq_add_neg] at hg
  exact hg

variable (K : PK calendar) (v : Key calendar) (t : Wave)

/-- A contribution uses the real public evaluation matrix of the date program. -/
def entry (j : Col) := negacyclicMul ((matrix K date).matrix t j) (v j)

def helperTerm (r : Rank) (i : Wave) := ∑ j : Lane, entry K v t (posH i r j)
def dcTerm (i : Wave) := ∑ j : Half, entry K v t (posD i j)
def idTerm (i : Wave) := entry K v t (posI i)
def tailTerm := ∑ j : Lane, entry K v t (posO j)

theorem guarded {k : ℕ} (P : Prop) [Decidable P] (x y : Fin k → PolyQ) :
    (∑ j, negacyclicMul (if P then x j else 0) (y j)) =
    if P then ∑ j, negacyclicMul (x j) (y j) else 0 := by
  by_cases h : P <;> simp [h,zero_negacyclicMul]

theorem helper_term (r : Rank) (i : Wave) :
    helperTerm K v t r i =
      (if t = i then contraction i (helperWords (K.2.2.2.1 0) r) (fun j => v (posH i r j)) else 0) -
      (if t = next i r then ∑ j : Lane, negacyclicMul (gad calendar 0 j) (v (posH i r j))
       else 0) := by
  simp only [helperTerm,entry,matrix_h,sub_negacyclicMul,Finset.sum_sub_distrib]
  rw [guarded,guarded]
  rfl

theorem dc_term (i : Wave) :
    dcTerm K v t i =
      if t = i then contraction i (primary K) (fun j => v (posD i j)) else 0 := by
  simp only [dcTerm,entry,matrix_d]
  rw [guarded]
  rfl

theorem id_term (i : Wave) :
    idTerm K v t i = if t = i then v (posI i) else 0 := by
  rw [idTerm,entry,matrix_i]
  by_cases h : t = i
  · rw [ite_eq_left h,ite_eq_left h,mono_one]
  · rw [ite_eq_right h,ite_eq_right h,zero_negacyclicMul]

theorem tail_term :
    tailTerm K v t = if t.val = 0 then contraction 0 (outPub K 0) (fun j => v (posO j)) else 0 := by
  simp only [tailTerm,entry,matrix_o,contraction_zero]
  rw [guarded]
  rfl

def messageAt := if t.val = 0 then K.2.1 0 else 0

def rowValue :=
  messageAt K t - (∑ r, ∑ i, helperTerm K v t r i) -
    (∑ i, (dcTerm K v t i + idTerm K v t i)) - tailTerm K v t

theorem target_value (T : Trap calendar) :
    (target K T date v t).u = rotate (256-t.val) (rowValue K v t) := by
  let term := fun j : Col => if j.val < 75520 then 0 else entry K v t j
  dsimp only [target,rotate]
  refine congrArg (autCoeffs calendar.n (group calendar (calendar.W-t.val))) ?_
  change messageAt K t - ∑ j, term j = _
  have ha (i : Wave) (j : Fin 295) : term (posA i j) = 0 :=
    ite_eq_left (anchor_coordinates i j).1
  have hh (i : Wave) (r : Rank) (j : Lane) : term (posH i r j) = entry K v t (posH i r j) :=
    ite_eq_right (by dsimp only [posH];omega)
  have hd (i : Wave) (j : Half) : term (posD i j) = entry K v t (posD i j) :=
    ite_eq_right (by dsimp only [posD];omega)
  have hi (i : Wave) : term (posI i) = entry K v t (posI i) :=
    ite_eq_right (by dsimp only [posI];omega)
  have ho (j : Lane) : term (posO j) = entry K v t (posO j) :=
    ite_eq_right (by dsimp only [posO];omega)
  rw [parts term,rowValue,Finset.sum_add_distrib]
  simp only [ha,hh,hd,hi,ho,Finset.sum_const_zero,zero_add,helperTerm,dcTerm,idTerm,tailTerm]
  exact (show ∀ x a b c d : PolyQ, x-(a+b+c+d) = x-a-(b+c)-d from
    fun x a b c d => by abel) _ _ _ _ _

#print axioms helper_term
#print axioms target_value
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
