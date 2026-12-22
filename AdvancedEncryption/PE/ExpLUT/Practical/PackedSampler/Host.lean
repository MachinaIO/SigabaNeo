import PE.ExpLUT.Practical.PackedSampler.Budget
import PE.ExpLUT.Practical.PackedSampler.Backing

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

def anchorResident (split spill : Bool) :=
  if split || spill then 0 else 256*W*N
def residentBytes (split spill : Bool) :=
  lowerResident split spill*32+anchorResident split spill*8
def fileBytes (split spill : Bool) :=
  (N*triangle-lowerResident split spill)*32+(256*W*N-anchorResident split spill)*8

theorem backing_payload (split spill : Bool) :
    lowerResident split spill≤N*triangle ∧ anchorResident split spill≤256*W*N ∧
    residentBytes split spill+fileBytes split spill=56754176000 ∧
    (split=true → residentBytes split spill=25*2^30 ∧ fileBytes split spill<31*2^30) := by
  cases split <;> cases spill <;> decide

def family (queries count : ℕ) := blocksBytes ((2+queries)*count*60)
def hostEval (n : ℕ) := family n 1+family n 16+family n 16
def hostPrimary := M*K*N*8+2*W*poly*4
def hostKey := N*M*K*32+8*W*N*8+max (128*N*32) pinned+
  (L*8+poly*8+poly*4+K*N*8)+queueHost
def hostDec (n : ℕ) := W*N*8+n*poly*4+queueHost

theorem host_bounds (hn : n≤4) :
    family n 1+family n 1≤hostEval n ∧
    family n 1+family n 16+family n 1≤hostEval n ∧
    hostEval n≤23357030400 ∧
    hostPrimary < 4*2^30 ∧ hostKey < 9*2^30 ∧ hostDec n < 2^27 ∧
    128*N*32≤pinned ∧ 2*N*48≤pinned := by
  interval_cases n <;> decide +kernel

theorem anchor_reads (split spill : Bool) (hr : r<256) (hi : i<W*N) :
    let rp := anchorResident split spill
    let cursor := r*(W*N)
    let m := splitAt rp cursor (W*N)
    cursor+W*N≤256*W*N ∧ cursor+i<256*W*N ∧
    cursor-rp+(W*N-m)≤256*W*N-rp := by
  have hb := anchor_cover hr hi
  exact ⟨hb.1,hb.2.2,(prefix_bounds (backing_payload split spill).2.1 hb.1).2.2.2.2⟩

theorem triangle_io (split spill : Bool) (hr : r<128) (hi : i<tile*triangle) :
    let rp := lowerResident split spill
    let cursor := r*(tile*triangle)
    let m := splitAt rp cursor (tile*triangle)
    cursor+tile*triangle≤N*triangle ∧ cursor+i<N*triangle ∧
    cursor-rp+(tile*triangle-m)≤N*triangle-rp := by
  have hb := tile_cover hr hi
  exact ⟨hb.1,hb.2.1,(prefix_bounds (backing_payload split spill).1 hb.1).2.2.2.2⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
