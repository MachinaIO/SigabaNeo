import PE.ExpLUT.Practical.PackedSampler.Mask
import PE.ExpLUT.Practical.PackedSampler.Physical

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

open PackedRing (actual)
variable {ms : Master}

/-- prepareLane clears this bit if any rounding call failed. Only a
surviving lane may download the shared rounding buffer. -/
def ready (ms : Master) (rp count : ℕ) (w rnd : Slice) (scratch : RowC) (l : ℕ) :=
  live w l=true ∧
    ∀ i<W*N, (roundingPass ms rp count w rnd scratch l i).isSome=true

def payload (ms : Master) (rp count : ℕ) (w rnd : Slice) (scratch : RowC) (l i : ℕ) :=
  (roundingPass ms rp count w rnd scratch l i).getD 0

def download (ms : Master) (rp count : ℕ) (w rnd : Slice) (scratch : RowC)
    (initial : ℕ → ℤ) (addr : ℕ) := by
  classical
  exact if ready ms rp count w rnd scratch (addr/(W*N)) then
    payload ms rp count w rnd scratch (addr/(W*N)) (addr%(W*N)) else initial addr

open scoped Classical
theorem delivered {w rnd : Slice} {scratch : RowC}
    (initial : ℕ → ℤ) (hi : i<W*N) :
    download ms p c w rnd scratch initial (l*W*N+i) =
      if _h : ready ms p c w rnd scratch l then
        payload ms p c w rnd scratch l i else initial (l*W*N+i) := by
  classical
  unfold download
  rw [show (l*W*N+i)/(W*N)=l by unfold W N at *;omega,
      show (l*W*N+i)%(W*N)=i by unfold W N at *;omega]
  split <;> rfl

theorem ready_iff (h : MasterOf ms I) (hl : l<c)
    (w rnd : Slice) (scratch : RowC) (p : ℕ) :
    ready ms p c w rnd scratch l ↔ live w l=true ∧ ∀ u, (expected I w rnd l u).isSome=true := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro hh u
    rw [← round_replay h hl w rnd scratch p]
    exact hh _ (by rw [coordinate_index];exact rect_range (row_lt u.1) u.2.isLt)
  · intro hh i hi
    obtain ⟨u,hu⟩ := coord_surj hi
    have he := round_replay h hl w rnd scratch p u
    rw [(coordinate_index u).trans hu] at he
    rw [he];exact hh u

theorem downloaded (h : MasterOf ms I) (ha : Admitted calendarProfile I.T 21000)
    (hl : l<c) (w rnd : Slice) (scratch : RowC) (initial : ℕ → ℤ)
    (hr : ready ms p c w rnd scratch l) :
    let out := fun u : Coordinate calendar =>
      download ms p c w rnd scratch initial (l*W*N+(FiniteSampler.coordinateOrder calendar u).val)
    (PackedRing.Rounded I (sampleRow w l) out
      (fun u => rnd l (FiniteSampler.coordinateOrder calendar u).val)) ∧
    ∀ u, |out u|<2^61 := by
  dsimp only
  suffices hr' : PackedRing.Rounded I (sampleRow w l)
      (fun u => download ms p c w rnd scratch initial (l*W*N+(FiniteSampler.coordinateOrder calendar u).val))
      (fun u => rnd l (FiniteSampler.coordinateOrder calendar u).val) from
    ⟨hr',PackedRing.round_bounds ha hr'⟩
  intro u
  have hi : (FiniteSampler.coordinateOrder calendar u).val<W*N := by
    rw [coordinate_index];exact rect_range (row_lt _) u.2.isLt
  have he := round_replay h hl w rnd scratch p u
  have hv := hr.2 _ hi
  rw [expected,ite_eq_left hr.1] at he
  dsimp only
  rw [delivered initial hi,dite_eq_left hr,payload,← he]
  generalize roundingPass ms p c w rnd scratch l _=z at hv ⊢
  cases z <;> first | contradiction | rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
