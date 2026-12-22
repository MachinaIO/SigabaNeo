import PE.ExpLUT.Practical.PackedSampler.Lower
import PE.ExpLUT.Practical.PackedSampler.Batches

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- One Apply thread. All noise rows use the full stride N even
though the output tile is frequency-major. -/
def applyWord (ms : Master) (resident : ℕ) (x : RowC) (lane s i : ℕ) :=
  let z := fun a => x (atCell lane a s)
  if i<M then
    let m := serial K c0 fun k => (trapAt (cache ms) s i k).times (z (M+k))
    serial (i+1) (m.scale (scales calendarBytes).cross)
      fun k => (streamed ms resident s i k).times (z k)
  else (z i).scale (scales calendarBytes).bottom

def slotRef (I : Input calendar) (u : Sample) : Sample :=
  bySlot calendar calendarBytes (trapBuffer 14 I.T)
    (lowerBuffer calendar calendarBytes (trapBuffer 14 I.T)) u

def Slot (x : RowC) (l : ℕ) (u : Sample) (s : Coeff) :=
  ∀ r, x (atCell l (rowId r) s) = u r s

variable {ms : Master} {x : RowC} {u : Sample}

theorem apply_top (h : MasterOf ms I) (resident : ℕ) (s : Coeff) (hx : Slot x l u s)
    (i : Fin M) :
    applyWord ms resident x l s i = slotRef I u (.inl i) s := by
  have he (k : Fin K) : x (atCell l (M+k.val) s) = u (.inr k) s := hx (.inr k)
  have hu (k : Fin M) : x (atCell l k s) = u (.inl k) s := hx (.inl k)
  simp only [applyWord,ite_eq_left i.isLt,serial_full K,serial_prefix i,trap_at h,he,hu,
    slotRef,bySlot]
  apply accumulate_congr
  intro k hk
  rw [streamed_eq h resident s i k (Finset.mem_filter.mp hk).2]

theorem apply_eq (h : MasterOf ms I) (resident : ℕ) (s : Coeff) (hx : Slot x l u s)
    (r : RowId) :
    applyWord ms resident x l s (rowId r) = slotRef I u r s := by
  cases r with
  | inl i => exact apply_top h resident s hx i
  | inr k =>
    rw [applyWord,ite_eq_right (show ¬rowId (.inr k)<M by change ¬M+k.val<M;omega)]
    dsimp only
    rw [hx (.inr k)]
    rfl

def resultTile (ms : Master) (resident : ℕ) (x : RowC) (lane base : ℕ) : RowC :=
  fun index => applyWord ms resident x lane (base+index/W) (index%W)

theorem result_eq (h : MasterOf ms I) (resident : ℕ) (s : Coeff) (hx : Slot x l u s)
    (r : RowId) :
    resultTile ms resident x l (tileBase s) (s.val%tile*W+rowId r) = slotRef I u r s := by
  have hr := row_lt r
  rw [resultTile,show (s.val%tile*W+rowId r)/W=s.val%tile by unfold W at *;omega,
    show (s.val%tile*W+rowId r)%W=rowId r by unfold W at *;omega,
    show tileBase s+s.val%tile=s.val by unfold tileBase tile;omega]
  exact apply_eq h resident s hx r

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
