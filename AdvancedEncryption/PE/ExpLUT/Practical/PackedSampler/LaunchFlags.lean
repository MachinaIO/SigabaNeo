import PE.ExpLUT.Practical.PackedSampler.Physical
import PE.ExpLUT.Practical.PackedSampler.Stream

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- Address all rows of a contiguous launch at once, using the lane
success proofs. In a mixed batch, the address base is shifted per lane. -/
theorem launch_clean {ms : Master} {x : RowC} {a : Active} (h : MasterOf ms I)
    (ha : Admitted calendarProfile I.T 21000)
    (hh : ∀ l<c, a l=true → ∃ z : Noise, Holds x l (whiteRows z))
    (rp : ℕ) :
    Clear (fun i : Fin (c*W*N) => a (i.val/(W*N))=true →
      (transformActive false a c x i).valid ∧ (launchCenters ms rp a c x i).valid) ∧
    (∀ b<128, ∀ l<c, a l=true → Clear (fun i : Fin (tile*W) =>
      (resultTile ms rp (runTiles ms rp a c (transformActive false a c x) b) l (b*tile) i).valid)) := by
  have hc := calendar_checked_words I ha
  constructor
  · apply sticky_success
    intro i h₁
    let l := i.val/(W*N)
    have hl : l<c := by have h := i.isLt;unfold l W N at *;omega
    obtain ⟨z,hz⟩ := hh l hl h₁
    let j : Fin (W*N) := ⟨i.val%(W*N),Nat.mod_lt _ (by decide)⟩
    have hv := checked_lane h hc hl h₁ hz rp
    have hf := ((sticky_clean ..).1 (hv.1 [j])).2 j (by simp)
    have ho := ((sticky_clean ..).1 (hv.2.2.1 [j])).2 j (by simp)
    have he : l*W*N+j.val=i.val := by rw [Nat.mul_assoc];exact Nat.div_add_mod' _ _
    rw [he] at hf ho
    exact ⟨hf,ho⟩
  · intro b hb l hl hv
    obtain ⟨z,hz⟩ := hh l hl hv
    exact (checked_lane h hc hl hv hz rp).2.1 b hb

/-- Attempt writes a separate status array. Its launch operator always
returns true, even on finite rejection. -/
def attemptOp (status : ℕ → ℤ) (i : ℕ) := (status i,true)
theorem attempt_flag (status : ℕ → ℤ) (xs : List ℕ) :
    sticky (fun i => (attemptOp status i).2=true) false xs=false :=
  sticky_success (fun _ => rfl) xs

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
