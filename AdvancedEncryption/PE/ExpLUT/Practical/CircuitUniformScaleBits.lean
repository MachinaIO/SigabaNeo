import PE.ExpLUT.Practical.CircuitUniformNorms
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.RationalTape
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables Binary
open Calibrated (Request Setting realPins scalePins choiceCount matrix spread)
open PreimageSampling FixedPoint
open Param (bits Rotation)
variable {A : Type} {E : A ↪ List Bool}

open ExpLUTSaved.CDT (U inv)
def tag (s : ℕ) := if s/U < 8 then s/U else 8 + (s/U).log2

def slot (s i : ℕ) : Bool :=
  if i < 129 then (U^2 / s).testBit i else decide (tag s = i-129)

theorem slot_eq (a : CDT.Params) (b : ℕ) (i : Fin (choiceCount b)) :
    slot a.sigma i.val = scalePins b a i := by
  refine Fin.addCases (m := 129) (n := b+9) ?_ ?_ i
  · intro k
    simp only [slot,Fin.val_castAdd,ite_eq_left k.isLt,scalePins,Fin.addCases_left,inv]
  · intro k
    simp only [slot,Fin.val_natAdd,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left,scalePins,Fin.addCases_right]
    have e : Calibrated.index a = tag a.sigma := by
      unfold Calibrated.index tag CDT.shift
      split <;> rfl
    rw [e]

def record (b s : ℕ) := (List.range (choiceCount b)).map (slot s)
theorem record_eq (a : CDT.Params) (b : ℕ) :
    record b a.sigma = bits (scalePins b) a := by
  apply List.ext_getElem
  · simp [record,Param.bits]
  intro i h l
  unfold record at h ⊢
  unfold Param.bits at l ⊢
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact slot_eq a b ⟨i,by simpa only [List.length_ofFn] using l⟩

variable {i b s : A → ℕ}
theorem tag_pt (hs : Bin E s) : Bin E (fun x => tag (s x)) := by
  have a := binary_div' hs (const U)
  simp only [tag,Nat.log2_eq_log_two]
  exact ite_decide (binary_lt' a (const 8)) a
    (binary_add' (const 8) (unary_to_binary.comp (binary_log_two.comp a)))

theorem slot_pt (hs : Bin E s) (hi : Unary E i) :
    ComputableTidilyInPolyTime (fun x => slot (s x) (i x)) E encBool := by
  exact ite_decide (unary_lt.comp (prod hi (const 129)))
    (binary_testBit (binary_div' (const _) hs) hi)
    (decide_eq' (tag_pt hs) (unary_to_binary.comp (unary_sub.comp (prod hi (const 129)))))

theorem record_pt (hb : Unary E b) (hs : Bin E s) :
    ComputableTidilyInPolyTime (fun x => record (b x) (s x)) E encBits := by
  unfold record
  apply mapBits
  · unfold Num choiceCount Unary at *; fun_prop
  · exact slot_pt (hs.comp (fst _ _)) (snd _ _)

end ExpLUTSaved.Uniform.RationalTape
