import PE.ExpLUT.Practical.PackedRing.Layout

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {big : Bool} {p c l w u : ℕ}

/-- A pass launches sixteen blocks per tower. Each owner below encodes
both a CUDA block and a lane-local iteration within that block. -/
def global (high : Bool) (b k : ℕ) := b/16*N+address high (b%16) k
def blockOf (high : Bool) (a : ℕ) := a/N*16+(owner high (a%N)).1
def localOf (high : Bool) (a : ℕ) := (owner high (a%N)).2

theorem block_owner (high : Bool) (hb : b < c*width big*16) (hk : k < 2048) :
    global high b k < c*width big*N ∧ blockOf high (global high b k) = b ∧
    localOf high (global high b k) = k ∧ global high b k / N % width big = b/16 % width big := by
  obtain ⟨ha,he⟩ := owner_addr high (Nat.mod_lt b (by decide : 0 < 16)) hk
  unfold global blockOf localOf
  rw [show (b/16*N+address high (b%16) k)%N=address high (b%16) k by unfold N at *;omega,
    he,show (b/16*N+address high (b%16) k)/N=b/16 by unfold N at *;omega]
  simp only
  refine ⟨?_,?_,trivial,trivial⟩ <;> unfold N at * <;> omega

theorem block_coverage (high : Bool) (ha : a < c*width big*N) :
    blockOf high a < c*width big*16 ∧ localOf high a < 2048 ∧
    global high (blockOf high a) (localOf high a) = a := by
  obtain ⟨hb,hk,he⟩ := addr_owner high (Nat.mod_lt a (by decide : 0 < N))
  unfold blockOf global localOf
  rw [show (a/N*16+(owner high (a%N)).1)%16=(owner high (a%N)).1 by omega,
    show (a/N*16+(owner high (a%N)).1)/16=a/N by omega,he]
  unfold N at *;omega

theorem block_disjoint (high : Bool) (hb : b < c*width big*16)
    (hp : p < c*width big*16) (hk : k < 2048) (hl : l < 2048)
    (h : global high b k = global high p l) : b=p ∧ k=l := by
  have hu := block_owner high hb hk
  rw [h] at hu
  have := block_owner high hp hl
  omega

def grid (c : ℕ) := min ((c+127)/128) 65535
def job (c block lane iter : ℕ) := block*128+lane+iter*(grid c*128)

theorem submit (hi : i < c) :
    0 < grid c ∧ grid c ≤ 65535 ∧
    ∃ b l j, b < grid c ∧ l < 128 ∧ job c b l j = i := by
  have h : 0 < grid c := by unfold grid;omega
  let stride := grid c*128
  have hr := Nat.mod_lt i (show 0 < stride by unfold stride;omega)
  refine ⟨h,by unfold grid;omega,(i%stride)/128,(i%stride)%128,i/stride,
    by unfold stride at *;omega,by omega,?_⟩
  unfold job
  rw [show i%stride/128*128+i%stride%128=i%stride by omega,mul_comm (i/stride)]
  exact Nat.mod_add_div i stride

theorem submit_unique (hb : b < grid c) (hl : l < 128) :
    job c b l j / (grid c*128) = j ∧ (job c b l j % (grid c*128))/128 = b ∧
      job c b l j % 128 = l := by
  have ⟨hd,hr⟩ := unflatten (w := grid c*128) (d := b*128+l) j (by omega)
  unfold flatten at *
  rw [job,add_comm,hd,hr,← mul_assoc]
  omega

/-- The word budget follows from the streaming Tile<V> constructor. -/
def Budget (big : Bool) (count : ℕ) := count*width big*N*4 ≤ 12*2^30

theorem launch_size (h : Budget big c) :
    c < 2^31 ∧ c*width big*16 < 2^31 ∧ c*width big*N < 2^32 ∧
    c*width big*N*4 < 2^64 := by
  cases big <;> simp only [Budget,N,width,ite_true,Bool.false_eq_true,ite_false] at * <;> omega

theorem submit_size (hc : c < 2^31) (hi : i < c*N) :
    c*N+127 < 2^64 ∧ i+grid (c*N)*128 < 2^64 ∧ i%N < N ∧ i/N < c := by
  unfold grid N at *;omega

theorem raw_count_wrap (big : Bool) :
    2^28 < (2:ℕ)^31 ∧ 2^28*width big*16 % 2^32 = 0 ∧ ¬ Budget big (2^28) := by
  unfold Budget;cases big <;> decide

theorem tile_src_range (big : Bool) (hc : c < 2^31) (ha : a < c*N) (ht : t < width big) :
    src big a t < c*width big*N ∧ src big a t*4+3 < 2^64 := by
  rw [src_eq]
  have h := offset_lt (submit_size hc ha).2.2.2 ht (submit_size hc ha).2.2.1
  cases big <;> simp only [width,N,ite_true,Bool.false_eq_true,ite_false] at * <;> omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
