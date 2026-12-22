import PE.ExpLUT.Practical.PackedSampler.Engine

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- A thread may consult its own cells and a shared read-only region.
Any finite prefix of writes by other threads leaves its observation
unchanged. The writes here have arbitrary values. -/
def commit {α β : Type} (x : α → β) (changes : List (α × β)) :=
  by
    classical
    exact changes.foldl (fun y a => Function.update y a.1 a.2) x

theorem visible {α β : Type} (x : α → β) (changes : List (α × β)) (u : α)
    (h : ∀ z ∈ changes, z.1≠u) : commit x changes u = x u := by
  classical
  induction changes generalizing x with
  | nil => rfl
  | cons z zs ih =>
    rw [commit,List.foldl_cons,← commit,ih _ (fun v hv => h v (by simp [hv]))]
    exact Function.update_of_ne (Ne.symm (h z (by simp))) _ _

theorem reorder_visible (x : RowC) (changes : List (ℕ × C))
    (h : ∀ z ∈ changes, ∃ t, t≠i ∧ ownsSwap t z.1)
    (hu : ownsSwap i u) : commit x changes u = x u := by
  apply visible
  intro z hz he
  obtain ⟨t,hn,ht⟩ := h z hz
  rw [he,owner_swap] at ht
  exact hn (ht.trans ((owner_swap _ _).mp hu).symm)

theorem butterfly_visible (x : RowC) (changes : List (ℕ × C))
    (h : ∀ z ∈ changes, owner k z.1≠i)
    (hu : u=low k i ∨ u=high k i) : commit x changes u = x u := by
  apply visible
  intro z hz he
  apply h z hz
  rw [he]
  rcases hu with rfl|rfl
  · exact (ownership _ _).1
  · exact (ownership _ _).2.1

def stageDiv (k : ℕ) := 2*k+1
def stageRankOne (k : ℕ) := 2*k+2
def stageScale := 2*M+1

theorem barriers (hk : k<M) :
    0<stageDiv k ∧ stageDiv k < stageRankOne k ∧
    stageRankOne k<stageDiv (k+1) ∧ stageRankOne k<stageScale ∧
    stageScale=531 := by unfold stageDiv stageRankOne stageScale M at *;omega

theorem span_loop (hk : k<15) :
    2≤2^(k+1) ∧ 2^(k+1)≤N ∧ 2^(k+1)*2=2^(k+2) ∧ 2^16>N ∧
    2^(k+2)≤65536 := by
  refine ⟨Nat.le_self_pow (by omega) _,Nat.pow_le_pow_right (by decide) hk,
    (pow_succ 2 (k+1)).symm,by decide,?_⟩
  exact Nat.pow_le_pow_right (by decide : 0<2) (show k+2≤16 by omega)

/-- Stream rank of each Apply and Scatter, even with skipped lanes.
The first next-tile upload follows every scatter in the current tile. -/
def uploadRank (b : ℕ) := 17*b
def applyRank (b l : ℕ) := uploadRank b+2*l+1
def scatterRank (b l : ℕ) := applyRank b l+1

theorem ordered (hl : l<8) :
    uploadRank b<applyRank b l ∧ applyRank b l<scatterRank b l ∧
    (∀ u, l<u → scatterRank b l<applyRank b u) ∧
    scatterRank b l<uploadRank (b+1) := by
  unfold scatterRank applyRank uploadRank;refine ⟨by omega,by omega,?_,by omega⟩;intros;omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
