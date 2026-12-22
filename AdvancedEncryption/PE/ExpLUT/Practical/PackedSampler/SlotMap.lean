import PE.ExpLUT.Practical.PackedSampler.Base

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

abbrev triples := 128*3
abbrev noiseWords := N*triples
abbrev startColumn := 8797921738752
abbrev columnWords := (2*W+K)*noiseWords
def columnBase (n row attempt : ℕ) := startColumn+(row*n+attempt)*columnWords
def columnEnd (n : ℕ) := startColumn+256*n*columnWords

theorem reserved (hr : r<256) (ht : t<n) (hn : n≤64) :
    startColumn ≤ columnBase n r t ∧ columnBase n r t+columnWords ≤ columnEnd n ∧
    columnEnd n+4*startColumn<2^64 ∧ columnWords=7801405440 := by
  have h := Nat.mul_le_mul_right n hr
  rw [Nat.succ_mul] at h
  unfold columnBase columnEnd startColumn columnWords noiseWords triples W K N;omega

theorem column_disjoint (ht : t<n) (hu : u<n)
    (hi : i<columnWords) (hj : j<columnWords)
    (he : columnBase n r t+i=columnBase n s u+j) :
    r=s ∧ t=u ∧ i=j := by
  unfold columnBase at he
  have hd : r*n+t=s*n+u ∧ i=j := rect_inj hi hj (Nat.add_left_cancel
    ((Nat.add_assoc _ _ _).symm.trans (he.trans (Nat.add_assoc _ _ _))))
  exact ⟨(rect_inj ht hu hd.1).1,(rect_inj ht hu hd.1).2,hd.2⟩

def tripleWord (s t j : ℕ) := (s*128+t)*3+j

theorem word_bound (hs : s<(2*W+K)*N) (ht : t<128) (hj : j<3) :
    tripleWord s t j<columnWords ∧ tripleWord s t j=s*triples+t*3+j := by
  unfold tripleWord columnWords noiseWords N W K triples at *;omega

theorem unique_word (ht : t<128) (hu : u<128) (hj : j<3) (hi : i<3)
    (he : tripleWord s t j=tripleWord r u i) : s=r ∧ t=u ∧ j=i := by
  unfold tripleWord at he;omega

theorem slot_banks (hi : i<W*N) (hj : j<L*N) (hd : d<2) :
    i<W*N+i ∧ W*N≤W*N+i ∧ W*N+i<2*W*N ∧ 2*W*N≤2*W*N+2*j+d ∧
    2*W*N+2*j+d<(2*W+K)*N ∧
    (W*N+i)*triples=W*noiseWords+i*triples ∧
    (2*W*N+2*j+d)*triples=2*W*noiseWords+(j*2+d)*triples ∧
    3*d+2<6 := by unfold noiseWords triples N L W K at *;omega

def digitAddr (i d : ℕ) := i/N*N+i+d*N

theorem pair_address (hi : i<L*N) (hd : d<2) :
    i/N<L ∧ digitAddr i d < K*N ∧
    digitAddr i d=(2*(i/N)+d)*N+i%N ∧ digitAddr i d/N/2=i/N ∧
    digitAddr i d/N%2=d ∧ digitAddr i d%N=i%N := by
  unfold digitAddr N L K at *;omega

theorem pair_inj (hi : i<L*N) (hj : j<L*N) (hd : d<2) (he : e<2)
    (h : digitAddr i d=digitAddr j e) : i=j ∧ d=e := by
  have hx := pair_address hi hd;have hy := pair_address hj he
  rw [h] at hx
  unfold N at *;omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
