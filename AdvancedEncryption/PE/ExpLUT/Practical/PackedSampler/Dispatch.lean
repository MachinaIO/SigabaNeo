import PE.ExpLUT.Practical.PackedSampler.Barrier
import PE.ExpLUT.Practical.PackedSampler.Queue

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- Number of reorder threads, one span's threads, Finish threads. -/
def fftWidths (r : ℕ) :=
  [r*N] ++ List.replicate 15 (r*N/2) ++ [r*N]

theorem fft_launch (hr : 0<r) (hu : r≤8*W) :
    (fftWidths r).length=17 ∧
    (∀ n ∈ fftWidths r, 0<n ∧ n≤2^31 ∧ blocks n*128=n) ∧
    blocks (r*N)=r*N/128 ∧ blocks (r*N/2)=r*N/256 := by
  obtain ⟨he,hf,hg,hh,hl,hk⟩ := direct_grid hr hu
  refine ⟨by simp [fftWidths],?_,hg.symm,hh.symm⟩
  intro n hn
  simp [fftWidths] at hn
  rcases hn with h|h|h <;> subst n <;> omega

theorem launch_widths :
    0<tile ∧ tile≤2^31 ∧ 0<tile*W ∧ tile*W≤2^31 ∧
    0<tile*M*M ∧ tile*M*M≤2^31 ∧
    0<L*N ∧ L*N≤2^31 ∧ 0<W*N ∧ W*N≤2^31 ∧
    128*N≤2^31 ∧ maxChunk≤2^31 ∧ 256≤1024 := by decide

theorem lift_grids (hc : 0<c) (hu : c≤M*K) :
    c≤2147483647/(16*2) ∧ c*2*16≤2147483647 ∧ c*2*N≤2147483647 ∧
    c*2*N>0 ∧ 2*48*1000000*K*N<
      calendar.qPrimes[0]*calendar.qPrimes[1] := by
  refine ⟨?_,?_,?_,?_,by decide⟩ <;> simp only [M,K,N] at * <;> omega

theorem setup_tiles (hb : b<63) :
    let base := b*128
    let rows := height base
    0<rows ∧ rows≤128 ∧ base*N+rows*N≤M*K*N ∧
    (∀ i<rows, chunk (base+i)=base ∧ base+i<M*K) ∧
    (b+1=63 → base+rows=M*K) := by
  simp only [height,chunk,M,K,N]
  refine ⟨by omega,by omega,by omega,?_,by omega⟩
  intros;omega

theorem sweep_tiles (hb : b<128) (hs : s<tile) (hi : i<M) (hk : k<K)
    (hj : j≤ i) :
    b*tile+s<N ∧
    (s*M+i)*K+k<tile*M*K ∧
    b*tile*M*K+((s*M+i)*K+k)=((b*tile+s)*M+i)*K+k ∧
    b*tile*M*K+tile*M*K≤N*M*K ∧
    s*triangle+tri i+j<tile*triangle ∧
    b*tile*triangle+tile*triangle≤N*triangle := by
  have hu : tri i+j<triangle := triangle_range hi hj
  unfold N M K tile triangle at *;omega

def fftCalls (a : Active) (c : ℕ) :=
  if (List.range c).all a then 1 else ((List.range c).filter a).length

def launched (a : Active) (c : ℕ) :=
  2*17*fftCalls a c + 128*2*((List.range c).filter a).length

theorem counts :
    63*(1+17+1)+128*(1+1)=1453 ∧
    launched (fun _ => true) 8=2082 ∧ launched (fun _ => true) 1=290 ∧
    launched (fun _ => false) 8=0 ∧ 8*32=256 := by decide

theorem any_mask (_ha : c≤8) (a : Active) (hc : 0<c) :
    let n := ((List.range c).filter a).length
    n≤c ∧ launched a c≤290*n ∧ (n=0 → launched a c=0) := by
  have hn := List.length_filter_le a (List.range c)
  rw [List.length_range] at hn
  have hu : fftCalls a c≤((List.range c).filter a).length := by
    unfold fftCalls;split
    · rename_i he
      rw [(List.filter_eq_self.mpr (List.all_eq_true.mp he)),List.length_range];omega
    · exact le_rfl
  unfold launched;omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
