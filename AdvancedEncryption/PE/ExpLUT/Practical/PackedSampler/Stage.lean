import PE.ExpLUT.Practical.PackedSampler.Base

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- ABI sizes in bytes for the source-level accounting. -/
abbrev cdtBytes := 192*16+3*8+3*24
abbrev rootDevice := 2*N*48+70*8+cdtBytes
abbrev ringObject := 3*2*L*8+(2*L*2*N+2*L+2*L*(2*L)+L*2*(2*L)+L)*16
abbrev tablesObject := 70*8+3*cdtBytes+2*L*4
abbrev pinned := tile*triangle*32
abbrev queueDevice := 4*N*(8+6*8+4)+4
abbrev queueHost := 4*N*(8+6*8+4+2*2)
abbrev trapUpload := 128*N*(8+48+32)+4
abbrev denseFactor := tile*(M*K*32+triangle*32+M*M*48)+4
abbrev tileResult := tile*(M*K*32+triangle*32+W*48)+4
abbrev perturbFoot (c : ℕ) :=
  c*W*N*48+max tileResult (W*N*8+queueDevice)
abbrev gadgetFoot := L*8+L*N*8+K*N*8+queueDevice

theorem queue_bounds (ha : a≤4*N) (hw : w≤6) (hd : d≤2) :
    a*8+a*w*8+a*4+4≤queueDevice ∧ a*8+a*w*8+a*4+a*d*2≤queueHost ∧
    2*4+4≤queueDevice := by
  have h₁ := Nat.mul_le_mul_left a hw
  have h₂ := Nat.mul_le_mul_left a hd
  unfold queueDevice queueHost N at *;omega

theorem sizes (hc : c≤8) :
    cdtBytes=3168 ∧ rootDevice=3149456 ∧ queueDevice=7864324 ∧
    rootDevice+trapUpload=372248212 ∧ rootDevice+denseFactor=1219927700 ∧
    rootDevice+perturbFoot 8=4072586900 ∧ rootDevice+gadgetFoot=22810380 ∧
    rootDevice+perturbFoot c≤4072586900 ∧ tile*M*K*32≤pinned ∧
    ringObject+tablesObject<32*2^20 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,
    by decide,by decide⟩
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul_right 48 (Nat.mul_le_mul_right N (Nat.mul_le_mul_right W hc))) _) _

theorem stage_guard (hn : 0<n) (hu : n≤8*W*N) (hw : 0<w) (hb : w≤cdtBytes)
    (h : i≤n) : 0<n ∧ n≤(2^64-1)/w ∧ i*w≤n*w ∧ n*w<2^64 := by
  have he : n*w≤8*W*N*cdtBytes := Nat.mul_le_mul hu hb
  refine ⟨hn,(Nat.le_div_iff_mul_le hw).mpr (he.trans (by decide)),
    Nat.mul_le_mul_right w h,he.trans_lt (by decide)⟩

theorem stage_counts (hc : 0<c) (hc' : c≤8) (hr : r<63) :
    0<min 128 (M*K-r*128) ∧ min 128 (M*K-r*128)*N≤128*N ∧
    0<c*W*N ∧ c*W*N≤8*W*N ∧ tile*M*M≤8*W*N ∧ tile*triangle≤8*W*N ∧
    tile*M*K≤tile*triangle ∧ tile*W≤8*W*N ∧ 4*N*6≤8*W*N ∧ 128*N≤8*W*N :=
  by unfold W M K N tile triangle;omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
