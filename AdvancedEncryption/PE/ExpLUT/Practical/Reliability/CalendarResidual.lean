import PE.ExpLUT.Practical.Reliability.CalendarSlots

/-! Packed preimage residual, inverse readback and the full 15 by 32768 spectrum test. -/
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

variable (K : PK calendar) (I : Input calendar) (Y : Memory)

def Matches := ∀ x : Column calendar,
  (∑ j : Fin calendar.mB, negacyclicMul (down calendar (K.1 0 j)) (combine x j)) = row I x

theorem matches_of_published {T : Trap calendar} (hp : GeneratedKey.Published K T)
    (F : FinitePE.BP calendar) (v : Key calendar) (i : Fin calendar.W) :
    Matches K (target K T F v i) := GeneratedKey.published_row hp F v i

def residual (x : AnchorInt) :=
  mac false true 0 calendar.mB (op true false 0 clear Y) (projected K) (encoded x)

def equation (x : AnchorInt) :=
  op false true 0 (mac true false 0 calendar.mB clear (projected K) (encoded x)) Y

theorem residual_eq (hp : Matches K I) (hy : Spec Y I.u)
    {x : AnchorInt} (hx : ∀ i, |x i| < 2^63) :
    download false (residual K Y x) = syndrome I (encodeAnchor x) := by
  have hv : Spec (op true false 0 clear Y) I.u := copy_eq 0 hy
  have hm := subtract (by decide) hv (projected_eq K) (encoded_eq hx)
  rw [syndrome,← hp]
  exact download_eq (p := 0) (X := residual K Y x) hm

theorem equation_eq (hp : Matches K I) (hy : Spec Y I.u)
    {x : AnchorInt} (hx : ∀ i, |x i| < 2^63) :
    Spec (equation K Y x) (row I (encodeAnchor x) - I.u) := by
  have hm := product (by decide) (projected_eq K) (encoded_eq hx)
  rw [← hp]
  exact minus_eq hm hy

theorem zero_of_empty {X : Memory} {u : Model false} (hx : Spec X u) (h : empty X = true) :
    u = 0 := by
  rw [empty,allZero_eq] at h
  have hs : Spectrum false (PackedRing.read false X 0) 0 := by
    intro m hm i
    have he := h ⟨PackedRing.index false m,(tower_index hm).1⟩ i
    change PackedRing.Rep m (X (offset false 0 (PackedRing.index false m) i)) _
    rw [he]
    exact spectrum_zero false m hm i
  exact unique (Spectrum.launch hx) hs.launch

theorem checked_iff (hp : Matches K I) (hy : Spec Y I.u)
    {x : AnchorInt} (hx : ∀ i, |x i| < 2^63) :
    empty (equation K Y x) = true ↔ row I (encodeAnchor x) = I.u := by
  have hm := equation_eq K I Y hp hy hx
  refine ⟨fun h => sub_eq_zero.mp (zero_of_empty hm h),fun he => ?_⟩
  rw [he,sub_self] at hm
  exact empty_of_zero hm

#print axioms residual_eq
#print axioms checked_iff
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
