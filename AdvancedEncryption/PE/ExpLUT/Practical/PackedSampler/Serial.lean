import PE.ExpLUT.Practical.PackedSampler.Local
import PE.ExpLUT.Practical.PackedSampler.LaunchFlags

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

variable {ms : Master} {a : Active}
def laneAt (i : ℕ) := i/(W*N)

def opTile (ms : Master) (rp : ℕ) (a : Active) (c b : ℕ) (x : RowC) :=
  runTile ms rp a c x b

theorem result_local (h : MasterOf ms I) (rp : ℕ) (x y : RowC)
    (he : ∀ i, laneAt i=l → x i=y i)
    (hb : b<128) (hi : i<tile*W) :
    resultTile ms rp x l (b*tile) i=resultTile ms rp y l (b*tile) i := by
  let s : Coeff := ⟨b*tile+i/W,by unfold W N tile at *;omega⟩
  let u : Sample := fun r j => x (atCell l (rowId r) j)
  have hx : Slot x l u s := fun _ => rfl
  have hy : Slot y l u s := by
    intro r
    exact (he _ (cell_address (Nat.lt_succ_self l) (row_lt r) s.isLt).2.1).symm
  obtain ⟨r,hr⟩ := row_surj (Nat.mod_lt i (by decide : 0<W))
  rw [resultTile,resultTile,← hr]
  exact (apply_eq h rp s hx r).trans (apply_eq h rp s hy r).symm

theorem tile_local (h : MasterOf ms I) (rp : ℕ) (a : Active) (c : ℕ) (hb : b<128) :
    Local laneAt (opTile ms rp a c b) := by
  intro x y j he
  simp only [opTile,runTile]
  split
  · exact result_local h rp x y he hb
      (rect_range (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
  · exact he j rfl

/-- Each Apply consumes the contents remaining after previous
Scatter calls. The lane's scratch result is committed before reuse. -/
def laneLoop (ms : Master) (rp : ℕ) (a : Active) (c : ℕ) (x : RowC) (b : ℕ) :=
  inPlaceLaunch laneAt (opTile ms rp a c b) (List.range c) x

theorem lane_loop (h : MasterOf ms I) (rp : ℕ) (a : Active) (c : ℕ) (x : RowC) (hb : b<128) :
    laneLoop ms rp a c x b = runTile ms rp a c x b := by
  funext j
  rw [laneLoop,concurrent (tile_local h rp a c hb) _ List.nodup_range]
  by_cases hj : laneAt j<c
  · rw [ite_eq_left (List.mem_range.mpr hj)];rfl
  · rw [ite_eq_right (mt List.mem_range.mp hj),runTile]
    unfold laneAt at hj;simp [hj]

def tileLoop (ms : Master) (rp : ℕ) (a : Active) (c : ℕ) (x : RowC) (n : ℕ) :=
  (List.range n).foldl (laneLoop ms rp a c) x

theorem sweep_eq (h : MasterOf ms I) (rp : ℕ) (a : Active) (c : ℕ) (x : RowC) (hn : n≤128) :
    tileLoop ms rp a c x n = runTiles ms rp a c x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tileLoop,runTiles,List.range_succ,List.foldl_append,List.foldl_cons,
      List.foldl_nil] at *
    rw [lane_loop h rp a c _ hn,ih (by omega)]

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
