import PE.ExpLUT.Practical.Correctness.Multiply

/-! Indexing of the actual radix packages and sorted helper rows. All
identities use the algebraic parameters only, including for the inverse
switch and the possible overlap of a switch with another inverse. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

theorem base_size (h : p.AlgOK) : 2 ≤ p.B ∧ p.W = p.B^p.r ∧ p.W = p.w*p.alphabet := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb,_,hw,ha,_⟩ := h
  exact ⟨hb,hw,ha⟩

theorem exp_bounds (h : p.AlgOK) {e : ℕ} (he : e ∈ p.switchingExponents) :
    0 < e ∧ e < p.W := by
  obtain ⟨hb,hw,_⟩ := base_size h
  obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  rw [List.mem_range] at ht hd
  have hp : 0 < p.B := by omega
  refine ⟨by positivity, ?_⟩
  rw [hw]
  exact (Nat.mul_lt_mul_of_pos_right (by omega : d+1 < p.B) (pow_pos hp t)).trans_le
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right hp ht)

theorem helper_bound (h : p.AlgOK) {e : ℕ} (he : e ∈ p.helperExponents) :
    e < p.W := by
  rw [Params.helperExponents, List.mem_eraseDups, List.mem_append] at he
  rcases he with he | he
  · exact (exp_bounds h he).2
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    have := exp_bounds h hd
    omega

theorem group_inj (h : p.AlgOK) {i j : ℕ} (hi : i < p.W) (hj : j < p.W)
    (he : group p i = group p j) : i = j := by
  have hm := congrArg (fun x : ℕ => (x : ZMod (2*p.n))) he
  simp only [group, Nat.cast_pow, ZMod.natCast_mod] at hm
  exact pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, Radix.order p h]; exact hi)
    (by rw [Set.mem_Iio, Radix.order p h]; exact hj) hm

theorem group_add (p : Params) (i j : ℕ) :
    group p (i+j) = group p i * group p j % (2*p.n) := by
  rw [group, group, group, pow_add, ← Nat.mul_mod]

theorem group_zero (h : p.AlgOK) : group p 0 = 1 := by
  obtain ⟨a,ha⟩ := h.1
  rw [group, pow_zero, Nat.mod_eq_of_lt]
  rw [ha]
  have : 0 < 2^a := by positivity
  omega

theorem group_mod (h : p.AlgOK) (e : ℕ) : group p (e % p.W) = group p e := by
  unfold group
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow, Nat.cast_pow, ← Radix.order p h, pow_mod_orderOf]

theorem group_composed (h : p.AlgOK) (i j : ℕ) (s : RingOf p) :
    aut p.n (group p i) (aut p.n (group p j) s) = aut p.n (group p (i+j)) s := by
  rw [aut_aut (GeneratedKey.group_odd h i), group_add, aut_mod_two_n]

theorem helper_mem {e : ℕ} (he : e ∈ p.switchingExponents) :
    group p e ∈ p.helperIndices ∧ group p (p.W-e) ∈ p.helperIndices := by
  have hh : ∀ j, j ∈ p.helperExponents → group p j ∈ p.helperIndices := by
    intro j hj
    rw [Params.helperIndices, List.mem_mergeSort]
    exact List.mem_map.mpr ⟨j,hj,rfl⟩
  constructor
  · apply hh
    rw [Params.helperExponents, List.mem_eraseDups, List.mem_append]
    exact Or.inl he
  · apply hh
    rw [Params.helperExponents, List.mem_eraseDups, List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨e,he,rfl⟩)

theorem helper_exp {k : ℕ} (hk : k ∈ p.helperIndices) :
    ∃ e ∈ p.helperExponents, group p e = k := by
  rw [Params.helperIndices, List.mem_mergeSort] at hk
  exact List.mem_map.mp hk

private theorem distinct (l : List ℕ) : l.eraseDups.Nodup := by
  match l with
  | [] => exact List.nodup_nil
  | a :: xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp, distinct _⟩
termination_by l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem helpers_nodup (h : p.AlgOK) : p.helperIndices.Nodup := by
  rw [Params.helperIndices]
  refine (List.mergeSort_perm _ _).symm.nodup (List.Nodup.map_on ?_ (distinct _))
  intro i hi j hj eq
  exact group_inj h (helper_bound h hi) (helper_bound h hj) eq

private def blocks (B n : ℕ) := (List.range n).flatMap fun j =>
  (List.range (B - 1)).map fun d => (d+1) * B^j

private theorem block_length (B n : ℕ) : (blocks B n).length = n*(B-1) := by
  simp [blocks,List.length_flatMap]

private theorem block_at (B n t d : ℕ) (ht : t < n) (hd : d < B-1) :
    (blocks B n)[t*(B-1)+d]? = some ((d+1)*B^t) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : blocks B (n+1) = blocks B n ++ ((List.range (B-1)).map fun i => (i+1)*B^n) := by
      simp [blocks, List.range_succ]
    rw [e]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h|rfl
    · rw [List.getElem?_append_left (by rw [block_length]; exact flat_lt h hd), ih h]
    · rw [List.getElem?_append_right (by rw [block_length]; omega), block_length,
        Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hd]
      rfl

def slot (p : Params) (t d : ℕ) := p.ell+t*(p.B-1)+(d-1)

theorem slot_spec {t d : ℕ} (ht : t < p.r) (hd : d < p.B) (hn : d ≠ 0) :
    p.ell ≤ slot p t d ∧ slot p t d < p.ell + (p.B-1)*p.r ∧
    switchExponent p (slot p t d) = d*p.B^t ∧ d*p.B^t ∈ p.switchingExponents := by
  have hl := flat_lt ht (by omega : d-1 < p.B-1)
  have he : p.switchingExponents[t*(p.B-1)+(d-1)]? = some (d*p.B^t) := by
    have he := block_at p.B p.r t (d-1) ht (by omega)
    rw [Nat.sub_add_cancel (by omega)] at he
    exact he
  unfold slot
  rw [Nat.mul_comm (p.B-1) p.r]
  refine ⟨by omega, by omega, ?_, List.mem_of_getElem? he⟩
  rw [switchExponent, Nat.add_assoc, Nat.add_sub_cancel_left, he]
  rfl

#print axioms group_inj
#print axioms helpers_nodup
#print axioms slot_spec
end
end AdvancedEncryption.ExpLUT.Practical.Correctness
