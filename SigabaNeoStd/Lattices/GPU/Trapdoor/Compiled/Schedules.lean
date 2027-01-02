import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Format

/-! All launch descriptors have positive, representable grid and block dimensions
and argument values. Addresses need only be in the allocated byte ranges.
In particular these bounds do not assume a successful key or proposal. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled

open Shape

variable {s : Shape} {a : Addresses}

/-- Bounds on the three live buffers of key generation. -/
structure Addresses.Key (s : Shape) (a : Addresses) : Prop where
  key : a.key+s.keyBytes ≤ 2^64
  tape : a.coins+8*s.keyWords ≤ 2^64
  temp : a.temp+8*(s.m*s.cells) ≤ 2^64

/-- A proposal and its work space share one allocation. The tape needs room
for the words of the current stage only. -/
structure Addresses.Draw (s : Shape) (a : Addresses) : Prop where
  key : a.key+s.keyBytes ≤ 2^64
  draw : a.work s+s.workBytes ≤ 2^64

theorem Addresses.key_lt (h : a.key+s.keyBytes ≤ 2^64) : a.key < 2^64 := by
  unfold Shape.keyBytes at h
  omega

theorem Addresses.Draw.work_lt (h : a.Draw s) : a.work s < 2^64 := by
  have h := h.draw
  unfold Shape.workBytes at h
  omega

theorem Addresses.Draw.draw_lt (h : a.Draw s) : a.draw < 2^64 :=
  lt_of_le_of_lt (Nat.le_add_right _ _) h.work_lt

theorem Addresses.Draw.comparison_lt (h : a.Draw s) : a.work s+s.comparison < 2^64 := by
  have h := h.draw
  unfold Shape.workBytes at h
  omega

namespace Launch

set_option maxHeartbeats 2000000

private theorem common_key (e : Shared) : (KeyOp.common e).sizes = e.sizes := rfl
private theorem common_sample (e : Shared) : (SampleOp.common e).sizes = e.sizes := rfl

private theorem simple {κ : Type} {sizes : κ → List ℕ} {op : κ} {x t y : ℕ} {args : List ℕ}
    (gx : 0 < x ∧ x < 2^31) (gy : 0 < y ∧ y ≤ 65535) (bt : 0 < t ∧ t ≤ 1024)
    (fit : Args (sizes op) args) : Fits sizes (grid1 op x args t y) :=
  ⟨⟨gx,gy,show 0 < 1 ∧ 1 ≤ 65535 by decide⟩, by simp [grid1,Block,bt],fit,Nat.zero_le _⟩

private theorem line {κ : Type} {sizes : κ → List ℕ} {op : κ} {n t : ℕ} {args : List ℕ}
    (hn : 0 < n ∧ n < 2^61) (bt : 0 < t ∧ t ≤ 1024)
    (fit : Args (sizes op) args) : Fits sizes (linear op n args t) :=
  ⟨linearGrid_ok hn, by simp [linear,Block,bt],fit,Nat.zero_le _⟩

private theorem mul64 {x y : ℕ} (hx : x < 2^32) (hy : y < 2^32) : x*y < 2^64 :=
  lt_of_lt_of_eq (Nat.mul_lt_mul_of_le_of_lt hx.le hy (by decide : 0 < 2^32)) (by decide)

private theorem public_tail (hs : s.Valid) (h : a.Key s) {i : ℕ} (hi : i < s.count) :
    publicRow s a i+8*s.m*s.count*s.n < 2^64 := by
  have hk := h.key
  unfold Shape.keyBytes Shape.bound at hk
  have hw : 1 ≤ s.width := hs.width_pos
  have hm : i+s.m*s.count ≤ s.dim*s.count := by
    have le := Nat.mul_le_mul_right s.count hw
    unfold dim
    rw [Nat.add_mul]
    omega
  have hc := Nat.mul_le_mul_right s.n hm
  have ht : publicRow s a i + 8*s.m*s.count*s.n ≤ a.key + s.row + 8*(s.coords*s.count) := by
    calc
      _ = a.key+s.row+8*((i+s.m*s.count)*s.n) := by unfold publicRow; ring
      _ ≤ a.key+s.row+8*((s.dim*s.count)*s.n) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _
      _ = _ := by unfold coords; ring
  omega

private theorem gram_zero (h : a.Key s) : gram s a 0 < 2^64 := by
  have hk := h.key
  unfold Shape.keyBytes Shape.bound at hk
  have he : gram s a 0 = a.key+s.row+8*(s.coords*s.count+s.cells*s.m) := by
    unfold gram Shape.gram
    ring
  have hm := Nat.mul_le_mul_left s.cells (Nat.le_add_right s.m s.width)
  change s.cells*s.m ≤ s.cells*s.dim at hm
  omega

variable (hs : s.Valid)
include hs

private theorem root_fits (h : a.Key s) (t : Modulus) {i : ℕ} (hi : i < 2^32) :
    Fits KeyOp.sizes (root s a t i) := by
  have hn := hs.n_le
  have np := hs.n_pos
  apply simple (by unfold blocks; omega) (by decide) (by decide)
  simp only [KeyOp.sizes,args_cons,args_nil,and_true]
  exact ⟨s.packed_lt,Addresses.key_lt h.key,t.packed_lt s.n,hi⟩

private theorem prepareTower_fits (h : a.Key s) (t : Modulus) {i : ℕ} (hi : i < s.count) :
    All KeyOp.sizes (prepareTower s a t i) := by
  have hm := hs.m_range
  have hw := hs.width_le
  have hp := hs.width_pos
  have hc := hs.cells_range
  have ht := hs.towers
  have hk := hs.key_pos
  have htmp := hs.temp_range
  have tail := public_tail hs h hi
  simp only [prepareTower,all_append,all_cons,all_nil,and_true]
  refine ⟨⟨⟨⟨root_fits hs h t (by omega),?_⟩,
    publicNtt_fits hs common_key _ _ _ _ _ _ _ (by omega)⟩,
    publicNtt_fits hs common_key _ _ _ _ _ _ _ (mul64 (by omega) hm.2)⟩,
    publicDot_fits hs common_key _ _ _ _ _ _ _ _ (by omega) (by omega),?_⟩
  · apply line htmp (by decide)
    simp only [KeyOp.sizes,args_cons,args_nil,and_true]
    have := h.temp
    have := h.tape
    exact ⟨s.packed_lt,s.tower_lt _ _,Addresses.key_lt h.key,by omega,by omega⟩
  · apply simple (by unfold blocks; omega) (by decide) (by decide)
    simp only [KeyOp.sizes,args_cons,args_nil,and_true]
    exact ⟨s.packed_lt,s.tower_lt _ _,tail⟩

theorem prepare_fits (h : a.Key s) : All KeyOp.sizes (prepare s a) := by
  have hm := hs.m_range
  have hw := hs.width_le
  have hp := hs.width_pos
  have hn := hs.n_le
  have np := hs.n_pos
  have cnt := s.limbs_range
  have ww : s.width*s.width < 2^64 := mul64 (by omega) (by omega)
  simp only [prepare,all_append,all_cons,all_nil,and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨root_fits hs h _ (by decide),root_fits hs h _ (by decide)⟩,?_⟩,
    ntt_fits hs common_key _ _ _ _ _ _ _ (by decide) (mul64 (by omega) hm.2)⟩,
    multiply_fits hs common_key _ _ _ _ _ _ _ _ _ _ cnt (by omega) hm.2 (by omega)⟩,?_⟩,
    ntt_fits hs common_key _ _ _ _ _ _ _ cnt ww⟩,?_⟩,
    ntt_fits hs common_key _ _ _ _ _ _ _ cnt ww⟩
  · apply all_flatMap
    rintro ⟨t,i⟩ hi
    exact prepareTower_fits hs h t (by simpa [count] using (List.mem_zipIdx hi).2.1)
  · refine ⟨?_,show Block (256,1,1) by unfold Block; decide,?_,Nat.zero_le _⟩
    · simp only [Grid,blocks]; omega
    · simp only [KeyOp.sizes,args_cons,args_nil,and_true]
      exact ⟨s.packed_lt,gram_zero h⟩
  · apply simple (by omega) (by decide) (by decide)
    simp only [KeyOp.sizes,args_cons,args_nil,and_true]
    exact ⟨s.packed_lt,Addresses.key_lt h.key⟩

private theorem proposeTower_fits (h : a.Draw s) {t : Modulus} (ht : t ∈ s.basis) (i : ℕ) :
    All SampleOp.sizes (proposeTower s a t i) := by
  have hd := hs.dim
  simp only [proposeTower,all_append,all_cons,all_nil,and_true]
  refine ⟨⟨⟨?_,publicNtt_fits hs common_sample _ _ _ _ _ _ _ (by omega)⟩,
    publicDot_fits hs common_sample _ _ _ _ _ _ _ _ (by decide) (by omega)⟩,
    publicNtt_fits hs common_sample _ _ _ _ _ _ _ (by decide)⟩
  apply line hs.coords_range (by decide)
  simp only [SampleOp.sizes,args_cons,args_nil,and_true,left,Shape.left,Nat.mul_zero,
    Nat.zero_mul,Nat.add_zero]
  exact ⟨s.packed_lt,h.draw_lt,h.work_lt,(hs.valid t ht).1.2.1⟩

theorem propose_fits (h : a.Draw s) (tape : a.coins+8*s.perturbWords ≤ 2^64) :
    All SampleOp.sizes (propose s a) := by
  have hd := hs.dim
  have hm := hs.m_range
  have hw := hs.width_le
  have hc := s.components_range
  unfold perturbWords at tape
  simp only [propose,all_append,all_cons,all_nil,and_true]
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,
    ntt_fits hs common_sample _ _ _ _ _ _ _ (by decide) (mul64 hd (by omega))⟩,
    multiply_fits hs common_sample _ _ _ _ _ _ _ _ _ _ (by decide) (by omega) hm.2 (by omega)⟩,
    ntt_fits hs common_sample _ _ _ _ _ _ _ (by decide) (mul64 (by omega) (by omega))⟩,?_,?_⟩
  · apply line hs.coords_range (by decide)
    simp only [SampleOp.sizes,args_cons,args_nil,and_true]
    exact ⟨s.packed_lt,show a.coins < 2^64 by omega,h.draw_lt⟩
  · apply all_flatMap
    rintro ⟨t,i⟩ hi
    exact proposeTower_fits hs h (by rw [(List.mem_zipIdx hi).2.2]; exact List.getElem_mem _) i
  · apply line hs.coords_range (by decide)
    simp only [SampleOp.sizes,args_cons,args_nil,and_true]
    exact ⟨s.packed_lt,h.draw_lt,h.work_lt⟩
  · apply simple hs.tiles_range (by decide) (by decide)
    simp only [SampleOp.sizes,args_cons,args_nil,and_true]
    exact ⟨s.packed_lt,h.draw_lt,h.work_lt⟩
  · apply simple (by decide) (by decide) (by decide)
    simp only [SampleOp.sizes,args_cons,args_nil,and_true]
    exact ⟨s.packed_lt,Addresses.key_lt h.key,h.draw_lt,h.work_lt,
      show a.coins+8*s.whiteWords < 2^64 by omega,by decide⟩

theorem refineOnce_fits (h : a.Draw s) {round : ℕ} (hr : round ≤ s.sampling.refinements) :
    All SampleOp.sizes (refineOnce s a round) := by
  have hw := hs.width_le
  have wp : s.width*planes < 2^64 := mul64 (by omega) (by decide)
  simp only [refineOnce,all_append,all_cons,all_nil,and_true]
  refine ⟨⟨⟨⟨?_,ntt_fits hs common_sample _ _ _ _ _ _ _ (by decide) wp⟩,
    multiply_fits hs common_sample _ _ _ _ _ _ _ _ _ _ (by decide) (by omega)
      (by omega) (by decide)⟩,ntt_fits hs common_sample _ _ _ _ _ _ _ (by decide) wp⟩,?_,?_,?_⟩
  · split
    · simp only [all_cons,all_nil,and_true]
      apply simple hs.tiles_range (by decide) (by decide)
      simp only [SampleOp.sizes,args_cons,args_nil,and_true]
      exact ⟨s.packed_lt,h.draw_lt,h.work_lt⟩
    · exact all_nil
  · apply simple hs.tiles_range (by decide) (by decide)
    simp only [SampleOp.sizes,args_cons,args_nil,and_true]
    exact ⟨s.packed_lt,h.work_lt⟩
  · apply simple hs.tiles_range (by decide) (by decide)
    simp only [SampleOp.sizes,args_cons,args_nil,and_true]
    exact ⟨s.packed_lt,h.draw_lt,h.work_lt⟩
  · apply simple (by decide) (by decide) (by decide)
    simp only [SampleOp.sizes,args_cons,args_nil,and_true]
    exact ⟨s.packed_lt,Addresses.key_lt h.key,h.draw_lt,h.work_lt,h.comparison_lt,
      lt_of_le_of_lt hr hs.rounds_lt⟩

theorem finish_fits (h : a.Draw s) (coins : a.coins < 2^64) (target : a.target < 2^64)
    (out : a.out < 2^64) : All SampleOp.sizes (finish s a) := by
  have hw := hs.width_le
  have hm := hs.m_range
  have hn := hs.n_le
  have np := hs.n_pos
  have cnt := s.corrections_range
  simp only [finish,all_append,all_cons,all_nil,and_true]
  refine ⟨⟨⟨⟨?_,ntt_fits hs common_sample _ _ _ _ _ _ _ cnt (by omega)⟩,
    multiply_fits hs common_sample _ _ _ _ _ _ _ _ _ _ cnt hm.2 (by omega) (by decide)⟩,
    ntt_fits hs common_sample _ _ _ _ _ _ _ cnt (by omega)⟩,?_⟩
  · intro j hj
    obtain ⟨⟨t,i⟩,_,rfl⟩ := List.mem_map.mp hj
    apply simple (by omega) (by decide) (by decide)
    simp only [SampleOp.sizes,args_cons,args_nil,and_true]
    exact ⟨s.packed_lt,s.tower_lt _ _,h.draw_lt,target,coins,h.work_lt,out⟩
  · apply line hs.coords_range (by decide)
    simp only [SampleOp.sizes,args_cons,args_nil,and_true]
    exact ⟨s.packed_lt,h.draw_lt,h.work_lt,out⟩

end Launch
end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
