import PE.ExpLUT.Practical.Reliability.CalendarIssued

/-! Decompose the full ciphertext phase. Both anchor factors are rotated, the identity vanishes and online correction uses the second gadget row. -/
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
set_option maxRecDepth 3600

variable (K : PK calendar) (q : Query) (v : Key calendar) (a : Disk)

def termA (i : Wave) :=
  rotate i (∑ j : Fin 295, negacyclicMul (deltaA K (ct K q) j) (combine (columns a i) j))

def termH (r : Rank) (i : Wave) :=
  contraction i (deltaH K (ct K q) r) (fun j => v (posH i r j)) +
    ∑ j : Lane, negacyclicMul (gad calendar 1 j) (v (posH i r j))

def termD (i : Wave) :=
  contraction i (deltaD K (ct K q)) (fun j => v (posD i j))

def termO :=
  contraction 0 (outCT K q) (fun j => v (posO j)) -
  contraction 0 (outPub K 1) (fun j => v (posO j))

def phaseValue :=
  (ct K q).2.1 - K.2.1 1 - (∑ i, termA K q a i) - (∑ r, ∑ i, termH K q v r i) -
    (∑ i, termD K q v i) - termO K q v

def phaseEntry (j : Col) := negacyclicMul (extended K date (ct K q) j) (expand v a j)

theorem phase_a (i : Wave) :
    (∑ j, phaseEntry K q v a (posA i j)) = termA K q a i := by
  simp only [phaseEntry,extended_a,expand,use_anchor]
  exact GeneratedKey.aut_dot calendar_algOK i (deltaA K (ct K q)) (combine (columns a i))

theorem phase_h (r : Rank) (i : Wave) :
    (∑ j, phaseEntry K q v a (posH i r j)) = termH K q v r i := by
  have h (j : Lane) : 75520 ≤ (posH i r j).val := by dsimp only [posH];omega
  simp only [phaseEntry,extended_h,expand,use_extension _ _ _ (h _),
    add_negacyclicMul,Finset.sum_add_distrib,termH,contraction]

theorem phase_d (i : Wave) :
    (∑ j, phaseEntry K q v a (posD i j)) = termD K q v i := by
  have h (j : Half) : 75520 ≤ (posD i j).val := by dsimp only [posD];omega
  simp only [phaseEntry,extended_d,expand,use_extension _ _ _ (h _),termD,contraction]

theorem phase_i (i : Wave) : phaseEntry K q v a (posI i) = 0 := by
  rw [phaseEntry,extended_i,zero_negacyclicMul]

theorem phase_o : (∑ j, phaseEntry K q v a (posO j)) = termO K q v := by
  have h (j : Lane) : 75520 ≤ (posO j).val := by dsimp only [posO];omega
  simp only [phaseEntry,extended_o,expand,use_extension _ _ _ (h _),termO,
    contraction_zero,outCT,outPub,sub_negacyclicMul,Finset.sum_sub_distrib]

theorem phase_value :
    phaseValue K q v a = (phase K date (expand v a) (ct K q)).coeffs := by
  have hs := parts (phaseEntry K q v a)
  simp only [phase_a,phase_h,phase_d,phase_i,phase_o,Finset.sum_const_zero,add_zero] at hs
  have he : (phase K date (expand v a) (ct K q)).coeffs =
      (ct K q).2.1 - K.2.1 1 - ∑ j, phaseEntry K q v a j := by
    simp only [FinitePE.phase,phaseEntry,Negacyclic.coeffs_sub,Negacyclic.coeffs_sum,
      Negacyclic.coeffs_mul]
  rw [he,hs,phaseValue]
  exact (show ∀ x a b c d : PolyQ, x-a-b-c-d = x-(a+b+c+d) from
    fun x a b c d => by abel) _ _ _ _ _

#print axioms phase_a
#print axioms phase_value
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
