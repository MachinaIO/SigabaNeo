import VerifiedGate.Entropy

/-! Concrete byte reservations for original, indexed and retry variants. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.CoinLoader
open SigabaNeo Cslib
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace Entropy
open FinitePE Correctness
open scoped ENNReal
noncomputable section

/-- Word reservations for each stage, using exactly eight bytes per 64-bit draw. -/
def Words {p : Params} (C : Core p) (s k e : Nat) : Prop :=
  C.setup.coinCount = s * 64 ∧ C.keyGen.coinCount = k * 64 ∧
    C.enc.coinCount = e * 64 ∧ C.dec.coinCount = 0

variable {p : Params} {C : Core p} {s k e : Nat}

theorem Words.aligned (h : Words C s k e) : ((s+k+e)*8) * 8 = C.tapeLength := by
  rw [Core.tapeLength,h.1,h.2.1,h.2.2.1]
  omega

theorem Words.joint (h : Words C s k e) (G : Gates C) (w : Core.Wiring)
    (hw : w.Valid C) (a : Address)
    (out : ByteArray → Option _root_.ExpLUT.Transcript)
    (ho : ∀ b, process (executeAt a) (budget C) (bundle G) w.inputs b (out b)) :
    (ideal ((s+k+e)*8)).map out = (C.tmJoint w).map (some ∘ Core.record) := by
  have he : out = result G w := funext fun b => (path G w hw a b _).mp (ho b)
  rw [he,distribution G w hw _ h.aligned, G.machines.joint_eq w hw]

private theorem smallHelpers : small.helperIndices.length = 3 := by
  rw [Params.helperIndices,List.length_mergeSort,List.length_map]
  decide +kernel

private theorem bigHelpers : calendar.helperIndices.length = 45 := by
  rw [Params.helperIndices,List.length_mergeSort,List.length_map]
  decide +kernel

theorem small_words : Words smallPE 437161984 11636736 2048 := by
  refine ⟨?_,?_,?_,rfl⟩
  · change setupBits small = _
    rw [setupBits,helpers,smallHelpers]
    rfl
  · change keyBits small = _
    rw [keyBits, Extension.small_slots]
    rfl
  · change encBits small = _
    rw [encBits,ite_eq_left (show small.sigmaChi = 0 from rfl)]
    rfl

theorem small23_words : Words ColumnRetry.small23 437161984 197529600 2048 := by
  refine ⟨small_words.1,?_,small_words.2.2⟩
  change ColumnRetry.allocation small 23 = _
  rw [ColumnRetry.allocation, Extension.slots, Extension.small_slots]
  rfl

theorem noisy_words : Words noisyPE 437161984 11636736 45811712 := by
  refine ⟨?_,?_,?_,rfl⟩
  · change setupBits smallNoisy = _
    rw [setupBits,helpers,show smallNoisy.helperIndices.length = 3 from smallHelpers]
    rfl
  · change keyBits smallNoisy = _
    rw [keyBits,FinitePE.extension,Params.keyLength,show smallNoisy.helperIndices.length = 3 from smallHelpers]
    rfl
  change encBits smallNoisy = _
  rw [encBits,ite_eq_right (show smallNoisy.sigmaChi ≠ 0 by norm_num [smallNoisy]),
    helpers,show smallNoisy.helperIndices.length = 3 from smallHelpers]
  rfl

theorem noisy23_words : Words ColumnRetry.noisy23 437161984 197529600 45811712 := by
  refine ⟨noisy_words.1,?_,noisy_words.2.2⟩
  change ColumnRetry.allocation smallNoisy 23 = _
  rw [ColumnRetry.allocation, Extension.slots, FinitePE.extension, Params.keyLength,
    show smallNoisy.helperIndices.length = 3 from smallHelpers]
  rfl

theorem calendar_words : Words calendarPE 29536938885120 10795081531392 1489518985216 := by
  refine ⟨?_,Extension.calendar_key_words.1,?_,rfl⟩
  · change setupBits calendar = _
    rw [setupBits,helpers,bigHelpers]
    rfl
  · change encBits calendar = _
    rw [encBits,ite_eq_right (show calendar.sigmaChi ≠ 0 by norm_num [calendar]),helpers,bigHelpers]
    rfl

theorem calendarFive_words : Words Extension.calendarFivePE 29536938885120 45986768486400 1489518985216 :=
  ⟨calendar_words.1,Extension.calendar_key_words.2.1,calendar_words.2.2⟩

theorem calendar23_words : Words ColumnRetry.calendar23 29536938885120 89924283924480 1489518985216 :=
  ⟨calendar_words.1,ColumnRetry.calendar_layout.1,calendar_words.2.2⟩

theorem calendar64_words : Words ColumnRetry.calendar64 29536938885120 171807835422720 1489518985216 := by
  refine ⟨calendar_words.1,?_,calendar_words.2.2⟩
  change ColumnRetry.allocation calendar 64 = _
  rw [ColumnRetry.allocation, Extension.slots, Extension.calendar_slots]
  rfl

#print axioms Words.joint
#print axioms calendar64_words
#print axioms noisy23_words
end
end Entropy

end VerifiedGate
