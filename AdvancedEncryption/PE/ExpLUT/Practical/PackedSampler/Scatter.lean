import PE.ExpLUT.Practical.PackedSampler.Batches

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

def scatterAddress (base lane index : ℕ) :=
  lane*W*N+base+(index%W*N+index/W)

theorem scatter_index (hl : l<c) (hb : b<128) (hi : i<tile*W) :
    let addr := scatterAddress (b*tile) l i
    addr<c*W*N ∧ addr/(W*N)=l ∧ addr/N%W=i%W ∧ addr%N=b*tile+i/W ∧
    addr%N/tile=b ∧ addr%N%tile*W+addr/N%W=i ∧
    addr=atCell l (i%W) (b*tile+i/W) := by
  have hs : b*tile+i/W<N := by unfold N W tile at *;omega
  have h := cell_address hl (Nat.mod_lt i (by decide : 0<W)) hs
  have he : scatterAddress (b*tile) l i = atCell l (i%W) (b*tile+i/W) := by
    unfold scatterAddress atCell;ring
  dsimp only at *
  rw [he,h.2.2.2.1,h.2.2.2.2.1,h.2.1]
  exact ⟨h.1,rfl,rfl,rfl,by unfold W tile at *;omega,by unfold W tile at *;omega,rfl⟩

theorem scatter_distinct (hl : l<c) (ht : t<c) (hb : b<128) (ha : a<128)
    (hi : i<tile*W) (hj : j<tile*W)
    (he : scatterAddress (b*tile) l i = scatterAddress (a*tile) t j) :
    l=t ∧ b=a ∧ i=j := by
  have hx := scatter_index hl hb hi
  have hy := scatter_index ht ha hj
  rw [he] at hx;omega

theorem apply_reads (hl : l<c) (hb : b<128) (hi : i<tile*W) (hr : r<W) :
    let addr := l*W*N+b*tile+(r*N+i/W)
    addr<c*W*N ∧ addr/(W*N)=l ∧ addr/N%W=r ∧ addr%N/tile=b ∧
    addr=atCell l r (b*tile+i/W) ∧ addr=scatterAddress (b*tile) l (i/W*W+r) ∧
    i/W*W+r<tile*W := by
  simp only [scatterAddress,atCell,N,W,tile] at *;omega

theorem lane_order (hl : l<c) (ht : t<c) (hb : b<128) (ha : a<128)
    (hi : i<tile*W) (hj : j<tile*W) (hr : r<W)
    (hne : a≠b ∨ t≠l) :
    t*W*N+a*tile+(r*N+j/W) ≠ scatterAddress (b*tile) l i := by
  obtain ⟨_,_,_,_,_,he,hu⟩ := apply_reads ht ha hj hr
  rw [he]
  intro h
  obtain ⟨h₁,h₂,_⟩ := scatter_distinct ht hl ha hb hu hi h
  omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
