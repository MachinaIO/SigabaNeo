import PE.ExpLUT.Practical.IR.WordDense
import PE.ExpLUT.Practical.IR.SlotFlags

/-! Full cache equivalence for the direct embedding path on the three concrete profiles, including the shared setup buffer. -/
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

open FastTransform SpectralSampler
variable {P : Profile p} {d : ℕ}

/-- Publishing a slot establishes both buffers, including all sticky
bits in the transformed trap. Only the scale and root format are
requirements on the profile. No size, conditioning, range or
distribution assumptions on the actual trap are needed. -/
theorem cache (hf : bits P = 64) (hr : P.roots = quantizedRoots p d)
    (I : Input p) (j : Fin p.n) (init t g : Buffer)
    (pub : (denseSlot P I d j).publish init = some (t,g)) : Cache P I j t g := by
  refine ⟨?_,factor_output hf hr I j init t g pub⟩
  intro k a
  let s := denseSlot P I d j
  have h := (slot_publish s init).mp (by rw [pub];rfl)
  have e := (s.publish_iff init t g).mp pub
  have clear := forward_clear s h.1 a a.isLt k k.isLt
  rw [← e.1]
  exact ⟨clear, (congrArg readC ((forward_value P I d j k a).exact clear)).trans
    (read_direct hf hr I j k a)⟩

def CheckedCache (P : Profile p) (d : ℕ) :=
  ∀ (I : Input p) (j : Fin p.n) (init t g : Buffer),
    (denseSlot P I d j).publish init = some (t,g) → Cache P I j t g

theorem small_cache : CheckedCache smallProfile 3 := cache rfl rfl
theorem noisy_cache : CheckedCache noisyProfile 3 := cache rfl rfl
theorem calendar_cache : CheckedCache calendarProfile 14 := cache rfl rfl

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
