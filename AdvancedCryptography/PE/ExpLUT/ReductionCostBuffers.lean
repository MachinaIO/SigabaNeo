import PE.ExpLUT.ReductionCostOwn
import PE.ExpLUT.ReductionCostDims
import PE.ExpLUT.ReductionAssembleSim

/-!
# Charging the reduction's own buffers

The names, widths and lengths of the reduction's buffers are all bounded by `limit`. Thus the
host bounds lookups of every buffer fresh for the adversary, including undeclared names.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Cost

open SigabaNeo.Circuit.Polynomial

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost
open SigabaNeo.Program

structure Small (M : ℕ) (b : Buffer) : Prop where
  name : b.name.length ≤ M
  len : ∃ n, b.length = .const n ∧ n ≤ M
  width : ∃ n, b.width = .const n ∧ n ≤ M

theorem small_cbuf {M n w : ℕ} {b : String} (hb : b.length ≤ M) (hn : n ≤ M) (hw : w ≤ M) :
    Small M (cbuf b n w) := ⟨hb, ⟨n, rfl, hn⟩, ⟨w, rfl, hw⟩⟩

theorem aux_bounds (C : Consts) :
    initial C ≤ limit C ∧ 16 ≤ limit C ∧ ownRaw.buffers.length + 8 ≤ limit C ∧
    C.W ≤ limit C ∧ C.L ≤ limit C ∧ C.inpLen ≤ limit C ∧ C.Lans ≤ limit C ∧ base C ≤ limit C := by
  unfold limit initial
  omega

theorem raw_small (C : Consts) (b : Buffer) (hb : b ∈ ownBufs C) : Small (limit C) b := by
  obtain ⟨b, h, rfl⟩ := List.mem_map.mp hb
  have ht := List.le_sum_of_mem (List.mem_map_of_mem (f := bufCharge C) h)
  change (rp ++ b.name).length + b.length.eval C.κ C.oenv + b.width.eval C.κ C.oenv ≤
    (ownRaw.buffers.map (bufCharge C)).sum at ht
  refine ⟨?_, ⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩ <;> simp only [limit] <;> omega

theorem scratch_small (C : Consts) (b : Buffer) (hb : b ∈ scratch C) : Small (limit C) b := by
  simp only [scratch, List.mem_append, List.mem_filter, List.mem_singleton] at hb
  rcases hb with ⟨hb, -⟩ | rfl
  · exact raw_small C b hb
  obtain ⟨-, h16, -, hw, -⟩ := aux_bounds C
  exact small_cbuf (le_trans (by decide) h16) (by omega) hw

theorem fold_le {α : Type} (f : α → ℕ) (M : ℕ) :
    ∀ (l : List α) (n : ℕ), n ≤ M → (∀ z ∈ l, f z ≤ M) →
      l.foldl (fun x z ↦ max x (f z)) n ≤ M
  | [], _, h, _ => h
  | z :: l, n, h, hl => fold_le f M l (max n (f z)) (max_le h (hl z List.mem_cons_self))
      (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht))

theorem zlen_le (C : Consts) : Zlen C ≤ limit C := by
  refine fold_le (fun b : Buffer ↦ b.length.eval 0 fun _ ↦ 0) _ _ _ (Nat.zero_le _) ?_
  intro b hb
  obtain ⟨n, he, hn⟩ := (scratch_small C b hb).len
  rw [he]
  exact hn

theorem own_small (C : Consts) (b : Buffer) (hb : b ∈ ownBuffers C) : Small (limit C) b := by
  obtain ⟨-, h16, -, hw, -, hi, -⟩ := aux_bounds C
  have h1 : 1 ≤ limit C := by omega
  have hz := zlen_le C
  simp only [ownBuffers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw_small C b hb
  · exact small_cbuf (le_trans (by decide) h16) h1 hw
  · exact small_cbuf (le_trans (by decide) h16) h1 h1
  · exact small_cbuf (le_trans (by decide) h16) h1 h1
  · exact small_cbuf (le_trans (by decide) h16) h1 h1
  · exact small_cbuf (le_trans (by decide) h16) hi h1
  · exact small_cbuf (le_trans (by decide) h16) h1 hw
  · exact small_cbuf (le_trans (by decide) h16) h1 hw
  · exact small_cbuf (le_trans (by decide) h16) hz h1

theorem host_shapes (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) :
    Shapes (rcircuit C A kA a) (limit C) := by
  intro x hx k env
  change ((rcircuit C A kA a).buffer? x |>.map Buffer.length |>.getD 0).eval k env ≤ limit C ∧
    ((rcircuit C A kA a).buffer? x |>.map Buffer.width |>.getD 0).eval k env ≤ limit C
  cases hb : (rcircuit C A kA a).buffer? x with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some b =>
    have hname := List.find?_some hb
    have hm := List.mem_of_find?_eq_some hb
    change b ∈ ownBuffers C ++ A.buffers.map (Buffer.prefixed ap) at hm
    rcases List.mem_append.mp hm with ho | ha
    · obtain ⟨-, ⟨l, hl, h1⟩, ⟨w, hw, h2⟩⟩ := own_small C b ho
      simp only [Option.map_some, Option.getD_some, hl, hw, Size.eval]
      exact ⟨h1, h2⟩
    · obtain ⟨b', -, rfl⟩ := List.mem_map.mp ha
      simp only [Buffer.prefixed, beq_iff_eq] at hname
      exact False.elim (hx.ne_append b'.name hname.symm)

/-- The bounds needed by the setup and the three handlers. `M` bounds buffer shapes, `D` is
the common bound on description and work of each expanded own algorithm. -/
structure Resources (C : Consts) (H : Implementation) (M D : ℕ) : Prop where
  large : 16 ≤ M
  W : C.W ≤ M
  L : C.L ≤ M
  input : C.inpLen ≤ M
  answer : C.Lans ≤ M
  buffers : (ownBuffers C).length ≤ M
  scratch : (Red.scratch C).length ≤ M
  small : ∀ b ∈ ownBuffers C, Small M b
  shape : Shapes H M
  own : ∀ (k : ℕ) (env : String → ℕ) (q : String), q.length ≤ M →
    ∀ alg ∈ ["init", "sel", "key", "chal"],
      nodeLen ((ownNode C alg).pfx q) + exactWork H k ((ownNode C alg).pfx q) env ≤ D

theorem resources :
    ∃ F, Poly 8 F ∧ ∀ (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm),
      Resources C (rcircuit C A kA a) (limit C) (F (base C, limit C)) := by
  obtain ⟨F, hF, h⟩ := Site.own_bound
  refine ⟨F, hF, fun C A kA a ↦ ?_⟩
  obtain ⟨hi, h16, hb, hw, hl, hin, ha, hx⟩ := aux_bounds C
  have hs := host_shapes C A kA a
  refine ⟨h16, hw, hl, hin, ha, ?_, ?_, own_small C, hs, ?_⟩
  · simpa only [ownBuffers, ownBufs, List.length_append, List.length_map, List.length_cons,
      List.length_nil] using hb
  · unfold scratch
    rw [List.length_append]
    have hlen : (ownBufs C).length = ownRaw.buffers.length := List.length_map _
    have hf := List.length_filter_le (fun b : Buffer ↦
      !(keptNames.map (rp ++ ·)).contains b.name) (ownBufs C)
    simp only [List.length_cons, List.length_nil]
    omega
  · intro k env q hq alg halg
    exact h ⟨C, _, k, q, env, "", base C, limit C, Nat.le_add_left _ _, hx, hq,
      global_good C hi, hs⟩ alg halg

theorem buffers_len {C : Consts} {H : Implementation} {M D : ℕ} (h : Resources C H M D) :
    buffersLen (ownBuffers C) ≤ M * (3 * M + 3) := by
  unfold buffersLen
  refine (sum_le_len_mul _ (3 * M + 3) _ ?_).trans (Nat.mul_le_mul_right _ h.buffers)
  intro b hb
  obtain ⟨hn, ⟨l, hl, h1⟩, ⟨w, hw, h2⟩⟩ := h.small b hb
  have : Nat.size l ≤ l := Nat.size_le.mpr Nat.lt_two_pow_self
  have : Nat.size w ≤ w := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [hl, hw, sizeLen]
  omega

end AdvancedCryptography.ExpLUT.Red.Cost
