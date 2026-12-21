import PE.ExpLUT.Practical.PackedSampler.Init
import PE.ExpLUT.Practical.PackedSampler.Lane

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

variable {ms : Master} {x : RowC} {a : Active} {z : Noise}

def successLane (ms : Master) (rp : ℕ) (a : Active) (c : ℕ) (x : RowC) (l : ℕ) (z : Noise)
    (I : Input calendar) :=
  let fw := transformActive false a c x
  let out := launchCenters ms rp a c x
  Clear (fun idx : Fin (W*N) => (fw (l*W*N+idx.val)).valid) ∧
  (∀ b<128, Clear (fun idx : Fin (tile*W) =>
    (resultTile ms rp (runTiles ms rp a c fw b) l (b*tile) idx).valid)) ∧
  Clear (fun idx : Fin (W*N) => (out (l*W*N+idx.val)).valid) ∧
  (∀ u : Coordinate calendar,
    let v := out (l*W*N+(SpectralSampler.index u.1 u.2).val)
    v.re.val = flatCenters 14 calendarBytes I calendarProfile z u ∧
    v.re.val = rawCenters 14 I calendarProfile z u ∧
    initPass v.re (loadQ calendarBytes.rounding) weightWords)

theorem atIndex {f : Sample} (hx : Holds x l f) (hv : ∀ r j, (f r j).valid) :
    Clear (fun idx : Fin (W*N) => (x (l*W*N+idx.val)).valid) := by
  apply sticky_success
  intro idx
  obtain ⟨u,hu⟩ := coord_surj idx.isLt
  rw [← hu,← Nat.add_assoc,← atCell,hx u.1 u.2]
  exact hv _ _

theorem checked_lane (h : MasterOf ms I) (hc : Certificate I) (hl : l<c) (ha : a l=true)
    (hx : Holds x l (whiteRows z)) (rp : ℕ) : successLane ms rp a c x l z I := by
  have ho := output_eq (resident:=rp) h hx hl ha
  refine ⟨atIndex (seed_fft hx hl ha) (hc.seeds z),fun b hb =>
    sticky_success (checked_apply h hc hl ha hx hb rp),
    atIndex ho (fun r j => hc.outputValid z (r,j)),?_⟩
  intro u
  dsimp only
  erw [index_eq u.1 u.2,← Nat.add_assoc,← atCell,ho u.1 u.2]
  exact ⟨rfl,congrFun (congrFun hc.equality _) _,(hc.init z u).2⟩

/-- Decoding an accepted integer seed leaves its sign unchanged. -/
def SeedOK (v : ℤ) :=
  some v ∈ (BlockSampler.draw
    ((generated calendarProfile factors calendar_geometry.initialized).seed)).support

def seedsOf (v : ℕ → ℤ) : Noise := fun i => (v i.val : ZMod (2*calendarProfile.seedCut+1))

theorem indexed_white {v : ℕ → ℤ} (hv : ∀ i<W*N, SeedOK (v i))
    (hw : ∀ i<W*N, x (l*W*N+i)=whiteWord (v i)) :
    Holds x l (whiteRows (seedsOf v)) := by
  intro r j
  have hu := rect_range (row_lt r) j.isLt
  rw [atCell,Nat.add_assoc,hw _ hu,whiteRows,seedsOf,index_eq,
    (seed_cast calendar_geometry (hv _ hu)).1]

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
