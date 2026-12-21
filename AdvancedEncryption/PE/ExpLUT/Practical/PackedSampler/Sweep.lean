import PE.ExpLUT.Practical.PackedSampler.Apply
import PE.ExpLUT.Practical.PackedSampler.Scatter

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- Apply reads from an immutable tile snapshot and Scatter commits it.
Different active lanes commute because their entire read/write footprints
are disjoint. -/
def runTile (ms : Master) (resident : ℕ) (a : Active) (c : ℕ) (x : RowC) (b : ℕ) : RowC :=
  fun addr =>
    let l := addr/(W*N)
    if l<c ∧ a l=true ∧ addr%N/tile=b then
      resultTile ms resident x l (b*tile) (addr%N%tile*W+addr/N%W)
    else x addr

def runTiles (ms : Master) (resident : ℕ) (a : Active) (c : ℕ) (x : RowC) (n : ℕ) :=
  (List.range n).foldl (runTile ms resident a c) x

variable {ms : Master} {x : RowC} {u : Sample} {a : Active} {resident : ℕ}

theorem tile_result (hl : l<c) (ha : a l=true) (s : Coeff) (r : RowId) :
    runTile ms resident a c x b (atCell l (rowId r) s) =
    if s.val/tile=b then resultTile ms resident x l (tileBase s) (s.val%tile*W+rowId r)
    else x (atCell l (rowId r) s) := by
  have h := cell_address hl (row_lt r) s.isLt
  simp only [runTile,h.2.1,h.2.2.2.1,h.2.2.2.2.1,hl,ha,true_and]
  split
  · rename_i he;rw [tileBase,he]
  · rfl

theorem progress (h : MasterOf ms I) (hl : l<c) (ha : a l=true) (hx : Holds x l u) (n : ℕ) :
    ∀ s : Coeff, ∀ r : RowId, runTiles ms resident a c x n (atCell l (rowId r) s) =
      if s.val/tile<n then slotRef I u r s else u r s := by
  induction n with
  | zero => intro s r;simp only [runTiles,List.range_zero,List.foldl_nil,
      Nat.not_lt_zero,ite_false,hx r s]
  | succ n ih =>
    intro s r
    rw [show runTiles ms resident a c x (n+1) =
        runTile ms resident a c (runTiles ms resident a c x n) n by
          rw [runTiles,List.range_succ,List.foldl_append];rfl,tile_result hl ha]
    by_cases he : s.val/tile=n
    · have hr : Slot (runTiles ms resident a c x n) l u s := by
        intro r;rw [ih,ite_eq_right (by omega)]
      rw [ite_eq_left he,ite_eq_left (by omega),result_eq h resident s hr]
    · rw [ite_eq_right he,ih];split_ifs <;> first | rfl | omega

theorem tiles_eq (h : MasterOf ms I) (hl : l<c) (ha : a l=true) (hx : Holds x l u) :
    Holds (runTiles ms resident a c x 128) l (slotRef I u) := by
  intro r s;rw [progress h hl ha hx]
  exact ite_eq_left (by have hu : s.val<N := s.isLt;unfold N at hu;unfold tile;omega)

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
