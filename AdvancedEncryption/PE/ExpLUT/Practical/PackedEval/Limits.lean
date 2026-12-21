import PE.ExpLUT.Practical.PackedEval.Residency

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

/-- Calendar NTT grid guard in transformBlocks, including the maximum
expanded branch temporary. Zero columns have no active blocks. -/
theorem grid_guard (hc : c≤1800) (big : Bool) :
    c≤2147483647/(16*width big) ∧ c*width big*16≤2147483647 ∧
    c*width big*N≤2147483647 ∧ Budget big c ∧
    (c*width big*16=0 ↔ c=0) := by
  have h := branch_budget hc big
  refine ⟨?_,by omega,by omega,h.1,?_⟩ <;>
    cases big <;> simp only [width,Bool.false_eq_true,ite_true,ite_false] <;> omega

/-- Nonempty allocation lists, measured in single q-polynomial tiles. -/
def branchTiles (c : ℕ) := [c*60,60,60,c*30,60*30,c*60,120]
def compactTiles := [120,2,60,8]
def shiftedTiles := [60,60,60,8]
def rootTiles := [60,8]
def switchTiles (n : ℕ) := [stateSize n,stateSize n,60,60,8]

theorem branch_footprint (hc : c=1 ∨ c=16) :
    (branchTiles c).sum = scratch c ∧ compactTiles.sum=compactPeak ∧
    shiftedTiles.sum ≤ compactPeak ∧ rootTiles.sum ≤ compactPeak ∧
    (∀ u ∈ branchTiles c ++ compactTiles ++ shiftedTiles ++ rootTiles, 0<u ∧ u≤1800) := by
  rcases hc with rfl|rfl <;> decide

theorem switch_footprint (hn : n≤14) :
    (switchTiles n).sum=2*stateSize n+60+helperPeak ∧
    ∀ u ∈ switchTiles n, 0<u ∧ u≤1800 := by
  simp [switchTiles,helperPeak,stateSize];omega

theorem room_for_tile {live used z count bytes : ℕ}
    (hl : live+peakBlocks n*blockBytes≤cap)
    (h : used+z≤peakBlocks n)
    (hc : 0<count) (hb : 0<bytes) (he : count*bytes=z*blockBytes) :
    0<count ∧ live+used*blockBytes≤cap ∧
    count ≤ (cap-(live+used*blockBytes))/bytes := by
  refine ⟨hc,(admission live hl).2 _ _ _ hb ?_⟩
  rw [he,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ h

def otherLive (n : ℕ) := 2*n*blockBytes

theorem secret_budget : otherLive n+peakBlocks n*blockBytes≤cap ↔ n≤13 := by
  unfold otherLive;rw [← Nat.add_mul];exact with_secrets

theorem lengths (hn : n ≤ 14) :
    let state := (2+n)*60*P
    let root := (2+n)*(1*60*P)
    let parents := 16*state
    root=state ∧ parents=(2+n)*(16*60*P) ∧
    0<state ∧ state<2^31 ∧ parents*4<2^63 ∧
    0<60*P ∧ 60*P<2^31 := by unfold P;omega

theorem active_columns (hn : n≤14) (hc : c=1 ∨ c=16) :
    ∀ u ∈ [1,2,30,60,120,c*60,c*30,60*30,(2+n)*60], 0<u ∧ u≤1800 := by
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
