import PE.ExpLUT.Practical.PackedSampler.Queue

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- Input.read checks before calling the external Store. -/
def readable (limit first stride width count : ℕ) :=
  width≠0 ∧ count≠0 ∧ width≤stride ∧ first<limit ∧ width≤limit-first ∧
  count-1≤(limit-first-width)/stride

theorem read_guard (ha : 0<a) (hw : 0<w) (hs : w≤s)
    (hu : b+a*s≤n) : readable n b s w a := by
  have hh : a*s=(a-1)*s+s := by rw [← Nat.succ_mul,show (a-1).succ=a by omega]
  refine ⟨by omega,by omega,hs,by omega,by omega,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  omega

theorem first_read (hu : b+n*d*triples≤p) (hd : 0<d) (ha : 0<a) (hs : s+a≤n) :
    readable p (b+s*d*triples) triples 3 (a*d) := by
  apply read_guard (Nat.mul_pos ha hd) (by decide) (by decide)
  rw [Nat.add_assoc,← Nat.add_mul,← Nat.add_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)) b).trans hu

theorem retry_read (hu : b+n*d*triples≤p) (hi : i<n) (hj : j<d) (ht : t<128) :
    readable p (b+(i*d+j)*triples+t*3) triples 3 1 := by
  have h := rect_range hi hj
  unfold readable triples at *
  refine ⟨by decide,by decide,by decide,by omega,by omega,Nat.zero_le _⟩

theorem column_parts (hr : r<256) (ht : t<n) (hn : n≤64) :
    let b := columnBase n r t
    let q := columnEnd n
    b+W*N*1*triples≤q ∧
    b+W*noiseWords+W*N*1*triples≤q ∧
    b+2*W*noiseWords+L*N*2*triples=b+columnWords ∧
    b+2*W*noiseWords+L*N*2*triples≤q ∧ q≤2^64-1 := by
  have hu := reserved hr ht hn
  have hp : columnEnd n≤2^64-1 := by have h := hu.2.2.1;omega
  dsimp only
  rw [Nat.add_assoc _ (W*noiseWords),Nat.add_assoc _ (2*W*noiseWords),
    show 2*W*noiseWords+L*N*2*triples=columnWords by decide]
  exact ⟨(Nat.add_le_add_left (by decide) _).trans hu.2.1,
    (Nat.add_le_add_left (by decide) _).trans hu.2.1,rfl,hu.2.1,hp⟩

theorem thread_queue (hi : i<n) (hn : n≤2^56) :
    let base := i/2^28*2^28
    let active := min (2^28) (n-base)
    0<active ∧ active≤2^31 ∧ base+2^28<2^64 ∧
    i-base<active ∧ base+(i-base)=i := by omega

theorem output_bytes (hw : w≤3) (hn : n≤4*N*2) (hi : i<n*w) (hj : j<8) :
    8*w*n≤2^64-1 ∧ 8*i+j<8*w*n ∧
    (∀ k, i<k → 8*i+j<8*k) := by
  have h := Nat.mul_le_mul_left n hw
  rw [Nat.mul_assoc,Nat.mul_comm w]
  unfold N at hn;refine ⟨by omega,by omega,?_⟩;intros;omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
