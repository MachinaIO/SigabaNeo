import PE.ExpLUT.Practical.PackedSampler.Race
import PE.ExpLUT.Practical.PackedSampler.Dispatch

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- Apply's private buffer is populated before Scatter. A byte at
any read address for this (tile,lane) is unaffected by all previous
(tile,lane) scatter stores. -/
def Earlier (b l c : ℕ) (addr : ℕ) :=
  ∃ a t i, a<128 ∧ t<c ∧ i<tile*W ∧ (a<b ∨ a=b ∧ t<l) ∧
    addr=scatterAddress (a*tile) t i

theorem unchanged (x : RowC) (writes : List (ℕ × C))
    (h : ∀ w ∈ writes, Earlier b l c w.1)
    (hl : l<c) (hb : b<128) (hi : i<tile*W) (hr : r<W) :
    let addr := l*W*N+b*tile+(r*N+i/W)
    commit x writes addr = x addr := by
  apply visible
  intro w hw
  obtain ⟨a,t,j,ha,ht,hj,he,hw⟩ := h w hw
  rw [hw]
  exact (lane_order ht hl ha hb hj hi hr (by omega)).symm

theorem cell_scatter {ms : Master} {a : Active} {x : RowC}
    (hl : l<c) (ha : a l=true) (hb : b<128) (hi : i<tile*W) (rp : ℕ) :
    runTile ms rp a c x b (scatterAddress (b*tile) l i) =
    resultTile ms rp x l (b*tile) i := by
  obtain ⟨_,hh,_,_,ht,he,_⟩ := scatter_index hl hb hi
  rw [runTile]
  simp only [hh,hl,ha,ht,true_and,ite_true,he]


end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
