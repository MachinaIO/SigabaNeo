import PE.ExpLUT.Practical.PackedEval.Slots

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

/-- The budget checked by Tile counts only live Tile allocations, excluding
host Family copies and separate staging allocations in indexed reads. -/
abbrev cap := 12*2^30
abbrev blockBytes := P*4
def scratch (c : ℕ) := c*60+60+60+c*30+60*30+c*60+2*60
abbrev helperPeak := 60+8
abbrev compactPeak := 2*60+2+60+8
def stateSize (n : ℕ) := (2+n)*60
def peakBlocks (n : ℕ) := 2*stateSize n + scratch 16 + compactPeak

theorem tile_sizes :
    60*N*8=8*blockBytes ∧ 60+60+helperPeak ≤ compactPeak ∧
    scratch 16=4440 ∧ compactPeak=190 ∧ cap/blockBytes=6553 := by decide

theorem high_peak (hn : n ≤ 14) (hc : c=1 ∨ c=16) :
    let s := stateSize n
    let high := peakBlocks n
    2*s+scratch c+compactPeak ≤ high ∧
    2*s+2*s+60+helperPeak ≤ high ∧
    2*s+4 ≤ high ∧ s+helperPeak ≤ high ∧
    high*blockBytes ≤ cap := by
  unfold stateSize peakBlocks scratch compactPeak helperPeak cap blockBytes P
  simp only [stateSize]
  omega

theorem admission (live : ℕ) (h : live+peakBlocks n*blockBytes ≤ cap) :
    n ≤ 14 ∧ ∀ used count bytes : ℕ, 0 < bytes →
      used+count*bytes ≤ peakBlocks n*blockBytes →
      live+used ≤ cap ∧ count ≤ (cap-(live+used))/bytes := by
  constructor
  · unfold cap peakBlocks stateSize scratch compactPeak blockBytes P at h;omega
  intro used count bytes hb hu
  rw [Nat.le_div_iff_mul_le hb]
  omega

theorem with_secrets : (2*n+peakBlocks n)*blockBytes ≤ cap ↔ n≤13 := by
  unfold cap peakBlocks stateSize scratch compactPeak blockBytes P;omega

theorem offline_prefetch : (60+peakBlocks 0)*blockBytes ≤ cap := by decide

theorem launch_bounds (hn : n≤14) (hc : c=1 ∨ c=16) :
    2+n < 2^31 ∧ (2+n)*2<2^31 ∧ (2+n)*c*60*P*4 < 2^63 ∧
    (2+n)*60≤1800 ∧ c*60≤1800 ∧ c*30≤1800 ∧
    jobs c < 2^31 ∧ P*60*2 < 2^31 ∧ P*295*2 < 2^31 := by
  rcases hc with rfl|rfl <;> simp only [jobs,ite_true,show (16:ℕ)≠1 by decide,ite_false,P] <;> omega

theorem anchor_tile (hw : 0<w) (hb : b+w ≤ 295) (hi : i<w) :
    b+i<295 ∧ 2*i*P+2*P ≤ 2*w*P ∧ 2*b*P+2*w*P ≤ 2*295*P ∧
    0<2*w*P ∧ 2*w*P<2^31 := by unfold P;omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
