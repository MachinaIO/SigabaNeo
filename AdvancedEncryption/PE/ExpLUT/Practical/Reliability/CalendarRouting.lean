import PE.ExpLUT.Practical.Reliability.CalendarPositions

/-! Helper ranks and the exact cyclic destination of each sparse correction. -/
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
set_option maxRecDepth 3000

def exponent (r : Rank) := exponents.get ⟨r.val,by
  rw [show exponents.length = 45 by decide +kernel];exact r.isLt⟩

def next (i : Wave) (r : Rank) : Wave :=
  ⟨(i.val+exponent r)%256,Nat.mod_lt _ (by decide)⟩

theorem exponent_mem (r : Rank) : exponent r ∈ exponents := List.get_mem _ _

theorem rank_eq (r : Rank) : rankOf (exponent r) = r.val :=
  (by decide +kernel : exponents.Nodup).idxOf_getElem r.val (by
    rw [show exponents.length = 45 by decide +kernel];exact r.isLt)

theorem sorted (r : Rank) :
    calendar.helperIndices[r.val]?.getD 1 = group calendar (exponent r) := by
  have h : r.val < exponents.length := by
    rw [show exponents.length = 45 by decide +kernel];exact r.isLt
  rw [indices,List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some,
    group,(group_index _ (exponent_mem r)).1]
  rfl

theorem cycles (t i : Wave) (r : Rank) :
    group calendar t.val =
      (group calendar i.val * group calendar (exponent r)) % (2*calendar.n) ↔ t = next i r := by
  rw [← Correctness.group_add,← Correctness.group_mod calendar_algOK (i.val+exponent r)]
  change group calendar t = group calendar (next i r) ↔ _
  exact ⟨fun h => Fin.ext (Correctness.group_inj calendar_algOK t.isLt (next i r).isLt h),
    fun h => congrArg (fun a : Wave => group calendar a.val) h⟩

def helperWords (f : Fin (helpers calendar) → Compact.R calendar) (r : Rank) (j : Lane) :=
  atD f (r.val*60+j.val)

theorem public_helper (K : PK calendar) (r : Rank) (j : Lane) :
    (toPublic K).H (group calendar (exponent r)) 0 j.val =
      helperWords (K.2.2.2.1 0) r j := by
  change atD _ (FinitePE.base calendar (calendar.generator^exponent r % (2*calendar.n)) j.val) = _
  rw [helper_column _ (exponent_mem r) j,rank_eq];rfl

theorem helper_coordinates (i : Wave) (r : Rank) (j : Lane) :
    let n := (posH i r j).val-75520
    n < 691200 ∧ n/2700 = i.val ∧ n/60%45 = r.val ∧ n%60 = j.val ∧ n%2700 = r.val*60+j.val := by
  dsimp only [posH]
  omega

theorem dc_coordinates (i : Wave) (j : Half) :
    let d := (posD i j).val-75520-691200
    d < 7680 ∧ d/30 = i.val ∧ d%30 = j.val := by
  dsimp only [posD]
  omega

theorem anchor_coordinates (i : Wave) (j : Fin 295) :
    (posA i j).val < 75520 ∧ (posA i j).val/295 = i.val ∧ (posA i j).val%295 = j.val := by
  dsimp only [posA]
  omega

#print axioms sorted
#print axioms cycles
#print axioms helper_coordinates
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
