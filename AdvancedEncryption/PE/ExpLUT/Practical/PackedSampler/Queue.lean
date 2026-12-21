import PE.ExpLUT.Practical.PackedSampler.SlotMap

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

abbrev maxChunk := 4*N
def capacity (n : ℕ) := min n maxChunk

theorem chunked (hi : i<n) :
    let cap := capacity n
    let base := i/cap*cap
    let active := min cap (n-base)
    0<cap ∧ cap≤maxChunk ∧ 0<active ∧ active≤cap ∧
    i=base+i%cap ∧ i%cap<active ∧ base+active≤n := by
  have hc : 0<capacity n := lt_min (by omega) (by decide)
  have hm := Nat.mod_lt i hc
  have he := Nat.div_add_mod' i (capacity n)
  exact ⟨hc,min_le_right _ _,by omega,by omega,he.symm,by omega,by omega⟩

theorem compact_queue {words draws : ℕ} (hi : i<a) (ha : a≤capacity n) (ht : t ≤ i) (hs : s<words)
    (hj : j<draws) (hk : k<capacity n) :
    i<capacity n ∧ t<capacity n ∧ t*words+s<capacity n*words ∧
    i*words+s<a*words ∧ k*draws+j<capacity n*draws ∧
    (t≠i → t*words+s< i*words) := by
  have hh := hi.trans_le ha
  refine ⟨hh,ht.trans_lt hh,rect_range (ht.trans_lt hh) hs,rect_range hi hs,
    rect_range hk hj,?_⟩
  exact fun h => rect_range (lt_of_le_of_ne ht h) hs

theorem queued_pair (hi : i<a) (ha : a≤capacity n) (hd : d<2) (hj : j<3)
    (hk : k<capacity n) :
    i*6+d*3+j<a*6 ∧ i*6+d*3+j<capacity n*6 ∧ k*2+d<capacity n*2 ∧
    a*6≤maxChunk*6 := by
  have : capacity n≤maxChunk := min_le_right _ _
  omega

theorem trial_counter (ht : t<128) :
    t+1<256 ∧ (¬t+1<128 → t+1=128) ∧
    (t+1<128 → (t+1)*3+2<triples) := by unfold triples;omega

theorem retry_keeps_lift (x : Fin 6 → ℕ) (y : Fin 3 → ℕ) (j : Fin 3) :
    let copied := fun i : Fin 6 => if h : i.val<3 then x i else y ⟨i.val-3,by omega⟩
    copied ⟨j.val,by omega⟩=x ⟨j.val,by omega⟩ ∧ copied ⟨3+j.val,by omega⟩=y j := by
  simp [j.isLt]

/-- All eight mask bits initially true. Each draw may clear its own
bit, and only the final survivors are copied out. -/
def retained (white round : ℕ → Bool) (l : ℕ) := white l && round l

theorem retained_iff (white round : ℕ → Bool) :
    retained white round l=true ↔ white l=true ∧ round l=true := by simp [retained]

theorem key_batch (hr : r<256) (hi : i<W*N) :
    let start := r/8*8
    let lane := r-start
    r/8<32 ∧ start≤r ∧ start+8≤256 ∧ lane<8 ∧ start+lane=r ∧
    lane*W*N+i<8*W*N ∧ 256-r≤256 ∧ 0<256-r :=
  by unfold W N at *;omega

theorem row_disjoint (hi : i<W*N) (hj : j<W*N) (hr : r≠s) :
    r*W*N+i≠s*W*N+j := by unfold W N at *;omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
