import SigabaNeoStd.Circuit.RingOps.Impl.RingGDecRun

/-!
# The running time of the bit-plane program

Upper bounds on the exact time of the phases of `SigabaNeoStd.Circuit.RingOps.Impl.RingGDecRun`, from a bound `M` on
the total length `tot` of the words of every intermediate store, and the lower bound of the idle
phase.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.BranchGate Cslib Turing

namespace GDecTM

open RotBlocksTM (rep tP tL tLoop iterate_snoc)

/-- The total length of the words. -/
def tot (r : Rc) : ℕ :=
  r.a0.length + r.a1.length + r.a2.length + r.x.length + r.un.length + r.uN.length + r.uK.length +
    r.t7.length + r.t8.length + r.t9.length + r.cA.length + r.cB.length + r.cC.length +
    r.cD.length + r.D.length + r.S.length + r.Wd.length + r.R.length + r.Y.length + r.O.length +
    r.z.length + r.T.length + r.U.length

theorem maxLen_st (r : Rc) : maxLen (st r) ≤ tot r := by
  refine maxLen_ofList_le fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold tot
  rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h <;> subst h <;> omega

theorem tPst (p : Prim 23) (r : Rc) {M : ℕ} (h : tot r ≤ M) : exactTime (.prim p) (st r) ≤ 2 * M + 5 :=
  tP p _ ((maxLen_st r).trans h)

theorem tLst (c : Fin 23) (p : Prim 23) (r : Rc) {M : ℕ} (h : tot r + (st r c).length ≤ M) :
    exactTime (.loop c (.prim p)) (st r) ≤ 2 + (st r c).length * (4 * M + 9) :=
  tL c p (st r) (by have := maxLen_st r; omega)

/-- A loop through the stores `G j`. -/
theorem time_loopG {k : ℕ} (C : Fin k) (body : Prog k) (G : ℕ → Tape.Store k) (X : List Bool)
    (hstep : ∀ j < X.length, ∀ w, run body (Function.update (G j) C w) =
      Function.update (G (j + 1)) C w) (M R : ℕ)
    (hM : ∀ j < X.length, maxLen (Function.update (G j) C (X.drop j)) ≤ M)
    (hR : ∀ j < X.length, exactTime body (Function.update (G j) C (X.drop (j + 1))) ≤ R) :
    exactTime (.loop C body) (Function.update (G 0) C X) ≤ 2 + X.length * (2 * M + 4 + R) := by
  have h := tLoop C body (Function.update (G 0) C X) M R (fun j hj => ?_)
  · rwa [Function.update_self] at h
  rw [Function.update_self] at hj
  rw [iter_loop C body G X hstep j hj.le, Tape.tailAt, Function.update_self, Function.update_idem,
    List.tail_drop]
  exact ⟨hM j hj, hR j hj⟩

/-! ### Loops over one primitive -/

theorem run_snoc19 (r : Rc) : run (.loop 13 (.prim (.snoc 19 false))) (st r) =
    st { r with O := r.O ++ List.replicate r.cD.length false, cD := [] } := by
  rw [run_loop_one 13 19 _ (fun l => l ++ [false]) (by decide) (fun s => rfl)]
  simp only [st_13, st_19, upd_13, upd_19, iterate_snoc]

theorem run_tail15 (r : Rc) : run (.loop 13 (.prim (.tail 15))) (st r) =
    st { r with S := r.S.drop r.cD.length, cD := [] } := by
  rw [run_loop_one 13 15 _ List.tail (by decide) (fun s => rfl)]
  simp only [st_13, st_15, upd_13, upd_15, iterate_tail]

theorem run_tail18 (r : Rc) : run (.loop 13 (.prim (.tail 18))) (st r) =
    st { r with Y := r.Y.drop r.cD.length, cD := [] } := by
  rw [run_loop_one 13 18 _ List.tail (by decide) (fun s => rfl)]
  simp only [st_13, st_18, upd_13, upd_18, iterate_tail]

/-! ### `jBody` and its loop -/

theorem arith_jBody (K M : ℕ) (hK : 1 ≤ K) :
    4 * (2 * M + 5) + 2 + (K - 1) * (4 * M + 9) + 2 + K * (4 * M + 9) ≤ 20 * K * (M + 3) := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring_nf
  nlinarith

theorem time_jBody (r : Rc) (K M : ℕ) (huK : r.uK = rep K) (hK : 1 ≤ K)
    (hM : tot r + 3 * K + 2 ≤ M) : exactTime jBody (st r) ≤ 20 * K * (M + 3) := by
  have hl : r.uK.length = K := by rw [huK, List.length_replicate]
  have hM' := hM
  simp only [tot] at hM'
  simp only [jBody, exactTime_seq, run_prim, Prim.apply, st_6, upd_13, st_13,
    run_snoc19, st_19, st_15, upd_19]
  refine le_trans (Nat.add_le_add (tPst _ _ (M := M) ?_) (Nat.add_le_add (tPst _ _ (M := M) ?_)
    (Nat.add_le_add (tLst _ _ _ (M := M) ?_) (Nat.add_le_add (tPst _ _ (M := M) ?_)
    (Nat.add_le_add (tPst _ _ (M := M) ?_) (tLst _ _ _ (M := M) ?_)))))) ?_
  all_goals try (simp only [tot, st_13, List.length_append, List.length_replicate,
    List.length_tail, List.length_nil, hl] at hM' ⊢)
  rotate_left
  all_goals try linarith [Nat.sub_le K 1, List.length_take_le 1 r.S]
  have := arith_jBody K M hK
  linarith

theorem length_plane_le (K : ℕ) (hK : 1 ≤ K) (S0 : List Bool) :
    ∀ j, (plane K j S0).length ≤ j * K
  | 0 => by simp [plane]
  | j + 1 => by
    rw [plane_succ, List.length_append, List.length_append, List.length_replicate, Nat.succ_mul]
    have := length_plane_le K hK S0 j
    have := List.length_take_le 1 (S0.drop (j * K))
    omega

theorem length_drop_le' (l : List Bool) (n : ℕ) : (l.drop n).length ≤ l.length :=
  (List.drop_sublist _ _).length_le

theorem time_jLoop (r : Rc) (K M : ℕ) (huK : r.uK = rep K) (hK : 1 ≤ K) (hcD : r.cD = [])
    (hM : tot r + r.cC.length * K + 3 * K + 2 ≤ M) :
    exactTime (.loop 12 jBody) (st r) ≤ 2 + r.cC.length * (2 * M + 4 + 20 * K * (M + 3)) := by
  let G : ℕ → Tape.Store 23 := fun j =>
    st { r with O := r.O ++ plane K j r.S, S := r.S.drop (j * K), cC := [] }
  have e0 : st r = Function.update (G 0) 12 r.cC := by
    simp only [G, upd_12, plane, List.range_zero, List.flatMap_nil, List.append_nil, Nat.zero_mul,
      List.drop_zero]
  have hM' := hM
  simp only [tot] at hM'
  rw [e0]
  refine time_loopG 12 jBody G r.cC (fun j _ w => ?_) M _ (fun j hj => ?_) (fun j hj => ?_)
  · simp only [G, upd_12]
    rw [run_jBody]
    simp only [plane_succ, huK, hcD, List.length_replicate, List.drop_drop, List.append_assoc,
      Nat.succ_mul, Nat.add_comm K (j * K)]
  · simp only [G, upd_12]
    refine (maxLen_st _).trans ?_
    have h1 := length_plane_le K hK r.S j
    have h2 := Nat.mul_le_mul_right K hj.le
    have h3 := length_drop_le' r.S (j * K)
    have h4 := length_drop_le' r.cC j
    simp only [tot, List.length_append]
    linarith
  · simp only [G, upd_12]
    refine time_jBody _ K M (by simpa using huK) hK ?_
    have h1 := length_plane_le K hK r.S j
    have h2 := Nat.mul_le_mul_right K (show j + 1 ≤ r.cC.length by omega)
    have h3 := length_drop_le' r.S (j * K)
    have h4 := length_drop_le' r.cC (j + 1)
    simp only [tot, List.length_append, Nat.succ_mul] at h2 ⊢
    linarith

/-! ### `iBody`, `elem`, `dropRow`, `out` -/

theorem arith_iBody (N K M : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    5 * (2 * M + 5) + 4 + K * (4 * M + 9) + N * (2 * M + 4 + 20 * K * (M + 3)) ≤
      40 * N * K * (M + 3) := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  ring_nf
  nlinarith [Nat.zero_le (N * K * M), Nat.zero_le (N * M), Nat.zero_le (K * M), Nat.zero_le (N * K)]

set_option maxHeartbeats 1000000 in
theorem time_iBody (r : Rc) (K N M : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hK : 1 ≤ K)
    (hN : 1 ≤ N) (hD : r.D.length ≤ K) (hS : r.S = []) (hcD : r.cD = []) (hcC : r.cC = [])
    (hM : tot r + r.Y.length + K + N + N * K + 3 * K + 2 ≤ M) :
    exactTime iBody (st r) ≤ 40 * N * K * (M + 3) := by
  have hN' : r.uN.length = N := by rw [huN, List.length_replicate]
  have hM' := hM
  simp only [tot, hS, hcD, hcC, List.length_nil, huK, List.length_replicate, hN'] at hM'
  simp only [iBody, exactTime_seq, run_prim, Prim.apply, st_18, upd_15, st_14, upd_13, run_tail15,
    st_5, upd_12]
  simp only [run_jLoop (K := K), huK, upd_15]
  have h3 := length_drop_le' r.Y r.D.length
  have h4 := length_plane_le K hK (r.Y.drop r.D.length) N
  have h5 := length_drop_le' (r.Y.drop r.D.length) (N * K)
  have h6 := Nat.sub_le r.D.length 1
  refine le_trans (Nat.add_le_add (tPst _ _ (M := M) ?_) (Nat.add_le_add (tPst _ _ (M := M) ?_)
    (Nat.add_le_add (tLst _ _ _ (M := M) ?_) (Nat.add_le_add (tPst _ _ (M := M) ?_)
    (Nat.add_le_add (time_jLoop _ K M rfl hK rfl ?_) (Nat.add_le_add (tPst _ _ (M := M) ?_)
      (tPst _ _ (M := M) ?_))))))) ?_
  rotate_right
  · simp only [st_13, st_12, hN', List.length_replicate]
    have h1 := Nat.mul_le_mul_right (4 * M + 9) hD
    have h2 := arith_iBody N K M hN hK
    linarith
  all_goals simp only [tot, st_13, hS, hcD, hcC, hN', List.length_nil, List.length_append,
    List.length_tail, List.length_replicate, huK]
  all_goals linarith only [hM', h3, h4, h5, h6, hD]

theorem length_planes_le (K : ℕ) (hK : 1 ≤ K) (N : ℕ) (Y : List Bool) :
    (planes K N Y).length ≤ K * (N * K) := by
  rw [planes, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (N * K) ?_).trans ?_
  · intro a ha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨b, -, rfl⟩ := ha
    exact length_plane_le K hK _ N
  · simp

theorem arith_elem (N K M : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    4 * (2 * M + 5) + 2 + K * (2 * M + 4 + 40 * N * K * (M + 3)) ≤ 50 * N * (K * K) * (M + 3) := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  ring_nf
  nlinarith [Nat.zero_le (N * K * M), Nat.zero_le (N * M), Nat.zero_le (K * M), Nat.zero_le (N * K),
    Nat.zero_le (N * K * K * M), Nat.zero_le (K * K * M), Nat.zero_le (N * K * K)]

/-- The stores of the plane loop. -/
def Gi (r : Rc) (K N i : ℕ) : Rc :=
  { r with D := rep (K - 1 - i),
           O := r.O ++ (List.range i).flatMap (fun i' => plane K N (r.Y.drop (K - 1 - i'))),
           cB := [] }

theorem Gi_step (r : Rc) (K N : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hS : r.S = [])
    (hcD : r.cD = []) (hcC : r.cC = []) (i : ℕ) (w : List Bool) :
    run iBody (Function.update (st (Gi r K N i)) 11 w) =
      Function.update (st (Gi r K N (i + 1))) 11 w := by
  simp only [Gi, upd_11]
  rw [run_iBody _ K N ?_ ?_]
  · simp only [rep, List.length_replicate, List.tail_replicate, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, List.append_assoc, hS, hcD, hcC, Nat.sub_sub,
      Nat.add_assoc]
  · simpa using huK
  · simpa using huN

theorem st_Gi0 (r : Rc) (K N : ℕ) (hD : r.D = rep (K - 1)) :
    st r = Function.update (st (Gi r K N 0)) 11 r.cB := by
  rw [upd_11]
  cases r
  simp only at hD
  subst hD
  simp [Gi]

theorem run_iLoop (r : Rc) (K N : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hS : r.S = [])
    (hcD : r.cD = []) (hcC : r.cC = []) (hD : r.D = rep (K - 1)) (hcB : r.cB = rep K) :
    run (.loop 11 iBody) (st r) = st { r with O := r.O ++ planes K N r.Y, cB := [], D := [] } := by
  rw [st_Gi0 r K N hD, run_loopG 11 iBody (fun i => st (Gi r K N i)) r.cB
    (fun i _ w => Gi_step r K N huK huN hS hcD hcC i w), hcB, List.length_replicate, upd_11]
  simp only [Gi, show K - 1 - K = 0 by omega, rep, List.replicate_zero, planes]

theorem time_iLoop (r : Rc) (K N M : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hK : 1 ≤ K)
    (hN : 1 ≤ N) (hS : r.S = []) (hcD : r.cD = []) (hcC : r.cC = []) (hD : r.D = rep (K - 1))
    (hcB : r.cB = rep K)
    (hM : tot r + K * (N * K) + r.Y.length + K + N + N * K + 3 * K + 2 ≤ M) :
    exactTime (.loop 11 iBody) (st r) ≤ 2 + K * (2 * M + 4 + 40 * N * K * (M + 3)) := by
  have hM' := hM
  simp only [tot, hS, hcD, hcC, hD, hcB, huK, huN, List.length_nil, List.length_replicate] at hM'
  rw [st_Gi0 r K N hD]
  have h := time_loopG 11 iBody (fun i => st (Gi r K N i)) r.cB
    (fun i _ w => Gi_step r K N huK huN hS hcD hcC i w) M (40 * N * K * (M + 3)) ?_ ?_
  · have hl : r.cB.length = K := by rw [hcB, rep, List.length_replicate]
    simpa only [hl] using h
  · intro i hi
    rw [hcB, List.length_replicate] at hi
    rw [upd_11]
    refine (maxLen_st _).trans ?_
    have h1 : ((List.range i).flatMap fun i' => plane K N (r.Y.drop (K - 1 - i'))).length ≤
        K * (N * K) := by
      rw [List.length_flatMap]
      refine (List.sum_le_length_nsmul _ (N * K) ?_).trans ?_
      · intro a ha
        simp only [List.mem_map, List.mem_range] at ha
        obtain ⟨b, -, rfl⟩ := ha
        exact length_plane_le K hK _ N
      · simp only [List.length_map, List.length_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hi.le
    have h2 := length_drop_le' r.cB i
    replace h1 : (Gi r K N i).O.length ≤ r.O.length + K * (N * K) := by
      simp only [Gi, List.length_append]; omega
    simp only [Gi, tot, List.length_append, List.length_replicate, List.length_nil, hcB, huN, huK,
      hS, hcD, hcC] at h1 h2 ⊢
    linarith only [hM', h1, h2, Nat.sub_le (K - 1) i, Nat.zero_le (N * K)]
  · intro i hi
    rw [hcB, List.length_replicate] at hi
    rw [upd_11]
    refine time_iBody _ K N M (by simpa [Gi] using huK) (by simpa [Gi] using huN) hK hN
      (by simp [Gi]; omega) (by simpa [Gi] using hS) (by simpa [Gi] using hcD)
      (by simpa [Gi] using hcC) ?_
    have h1 : ((List.range i).flatMap fun i' => plane K N (r.Y.drop (K - 1 - i'))).length ≤
        K * (N * K) := by
      rw [List.length_flatMap]
      refine (List.sum_le_length_nsmul _ (N * K) ?_).trans ?_
      · intro a ha
        simp only [List.mem_map, List.mem_range] at ha
        obtain ⟨b, -, rfl⟩ := ha
        exact length_plane_le K hK _ N
      · simp only [List.length_map, List.length_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hi.le
    have h2 := length_drop_le' r.cB (i + 1)
    replace h1 : (Gi r K N i).O.length ≤ r.O.length + K * (N * K) := by
      simp only [Gi, List.length_append]; omega
    simp only [Gi, tot, List.length_append, List.length_replicate, List.length_nil, hcB, huN, huK,
      hS, hcD, hcC] at h1 h2 ⊢
    linarith only [hM', h1, h2, Nat.sub_le (K - 1) i, Nat.zero_le (N * K)]

theorem time_elem (r : Rc) (K N M : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hK : 1 ≤ K)
    (hN : 1 ≤ N) (hS : r.S = []) (hcD : r.cD = []) (hcC : r.cC = []) (hcB : r.cB = [])
    (hD : r.D = []) (hM : tot r + K * (N * K) + r.Y.length + 3 * K + N + N * K + 3 * K + 2 ≤ M) :
    exactTime elem (st r) ≤ 50 * N * (K * K) * (M + 3) := by
  have hM' := hM
  simp only [tot, hS, hcD, hcC, hcB, hD, huK, huN, List.length_nil, List.length_replicate] at hM'
  simp only [elem, exactTime_seq, run_prim, Prim.apply, st_6, upd_14, st_14, upd_11]
  rw [run_iLoop _ K N (by simpa using huK) (by simpa using huN) (by simpa using hS)
    (by simpa using hcD) (by simpa using hcC) (by simp [huK]) (by simp [huK])]
  refine le_trans (Nat.add_le_add (tPst _ _ (M := M) ?_) (Nat.add_le_add (tPst _ _ (M := M) ?_)
    (Nat.add_le_add (tPst _ _ (M := M) ?_) (Nat.add_le_add (time_iLoop _ K N M
      (by simpa using huK) (by simpa using huN) hK hN (by simpa using hS) (by simpa using hcD)
      (by simpa using hcC) (by simp [huK]) (by simp [huK]) ?_) (tPst _ _ (M := M) ?_))))) ?_
  rotate_right
  · have := arith_elem N K M hN hK
    linarith only [this]
  all_goals simp only [tot, hS, hcD, hcC, hcB, hD, huK, huN, List.length_nil, List.length_append,
    List.length_tail, List.length_replicate, rep]
  all_goals try (have h1 : (planes K N r.Y).length ≤ K * (N * K) := length_planes_le K hK N r.Y)
  all_goals linarith only [hM', Nat.sub_le K 1, Nat.zero_le (N * K), h1]

theorem time_dropRow (r : Rc) (K N M : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hK : 1 ≤ K)
    (hN : 1 ≤ N) (hcD : r.cD = []) (hcC : r.cC = []) (hM : tot r + N + 2 * K + 2 ≤ M) :
    exactTime dropRow (st r) ≤ 20 * N * K * (M + 3) := by
  have hM' := hM
  simp only [tot, hcD, hcC, huK, huN, List.length_nil, List.length_replicate] at hM'
  let G : ℕ → Tape.Store 23 := fun j => st { r with Y := r.Y.drop (j * K), cC := [] }
  have e0 : st { r with cC := r.uN } = Function.update (G 0) 12 r.uN := by
    simp only [G, upd_12, Nat.zero_mul, List.drop_zero]
  simp only [dropRow, exactTime_seq, run_prim, Prim.apply, st_5, upd_12]
  rw [e0]
  have hb : ∀ j < r.uN.length, exactTime (.seq (.prim (.copy 13 6)) (.loop 13 (.prim (.tail 18))))
      (Function.update (G j) 12 (r.uN.drop (j + 1))) ≤ 10 * K * (M + 3) := by
    intro j hj
    simp only [G, upd_12, exactTime_seq, run_prim, Prim.apply, st_6, upd_13]
    have h1 := length_drop_le' r.Y (j * K)
    have h2 := length_drop_le' r.uN (j + 1)
    refine le_trans (Nat.add_le_add (tPst _ _ (M := M) ?_) (tLst _ _ _ (M := M) ?_)) ?_
    · simp only [tot, hcD, huK, huN, List.length_nil, List.length_replicate] at h2 ⊢
      linarith only [hM', h1, h2]
    · simp only [tot, st_13, hcD, huK, huN, List.length_nil, List.length_replicate] at h2 ⊢
      linarith only [hM', h1, h2]
    · simp only [st_13, huK, List.length_replicate]
      nlinarith
  refine le_trans (Nat.add_le_add (tPst _ _ (M := M) ?_) (time_loopG 12 _ G r.uN
    (fun j _ w => ?_) M _ (fun j hj => ?_) hb)) ?_
  · simp only [tot, hcD, hcC, huK, huN, List.length_nil, List.length_replicate]
    linarith only [hM']
  · simp only [G, upd_12]
    rw [run_dropBody]
    simp only [huK, hcD, rep, List.length_replicate, List.drop_drop, Nat.succ_mul]
  · simp only [G, upd_12]
    refine (maxLen_st _).trans ?_
    have h1 := length_drop_le' r.Y (j * K)
    have h2 := length_drop_le' r.uN j
    simp only [tot, hcD, huK, huN, List.length_nil, List.length_replicate] at h2 ⊢
    linarith only [hM', h1, h2]
  · rw [huN, List.length_replicate]
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    ring_nf
    nlinarith [Nat.zero_le (N * K * M), Nat.zero_le (N * M), Nat.zero_le (K * M),
      Nat.zero_le (N * K)]

theorem time_eBody (r : Rc) (K N M : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hK : 1 ≤ K)
    (hN : 1 ≤ N) (hS : r.S = []) (hcD : r.cD = []) (hcC : r.cC = []) (hcB : r.cB = [])
    (hD : r.D = []) (hM : tot r + K * (N * K) + r.Y.length + 6 * K + N + N * K + 2 ≤ M) :
    exactTime eBody (st r) ≤ 70 * N * (K * K) * (M + 3) := by
  rw [eBody, exactTime_seq, run_elem _ K N huK huN hS hcD hcC]
  have h1 := time_elem r K N M huK huN hK hN hS hcD hcC hcB hD (by linarith only [hM])
  have h2 := time_dropRow { r with O := r.O ++ planes K N r.Y, cB := [], D := [] } K N M
    (by simpa using huK) (by simpa using huN) hK hN
    (by simpa using hcD) (by simpa using hcC) ?_
  · have h3 : 20 * N * K * (M + 3) ≤ 20 * N * (K * K) * (M + 3) := by
      have := Nat.mul_le_mul_left K hK
      have := Nat.mul_le_mul_right (20 * N) this
      have := Nat.mul_le_mul_right (M + 3) this
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
    linarith only [h1, h2, h3]
  · have h4 := length_planes_le K hK N r.Y
    have hM' := hM
    simp only [tot, hS, hcD, hcC, hcB, hD, huK, huN, List.length_nil, List.length_replicate] at hM'
    simp only [tot, hS, hcD, hcC, hD, huK, huN, List.length_nil, List.length_replicate,
      List.length_append]
    linarith only [hM', h4, Nat.zero_le (N * K), Nat.zero_le (K * (N * K))]

theorem length_allPlanes_le (K : ℕ) (hK : 1 ≤ K) (N : ℕ) (Y : List Bool) :
    ∀ e, (allPlanes e N K Y).length ≤ e * (K * (N * K))
  | 0 => by simp [allPlanes]
  | e + 1 => by
    have := length_allPlanes_le K hK N Y e
    have := length_planes_le K hK N (Y.drop (e * (N * K)))
    simp only [allPlanes, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append] at this ⊢
    rw [Nat.succ_mul]
    simp only [allPlanes] at *
    omega

theorem arith_out (n N K M : ℕ) (hn : 1 ≤ n) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    2 * M + 5 + (2 + n * (2 * M + 4 + 70 * N * (K * K) * (M + 3))) ≤
      80 * n * N * (K * K) * (M + 3) := by
  have hP : 1 ≤ N * (K * K) := Nat.mul_le_mul hN (Nat.mul_le_mul hK hK)
  have h1 : n * (M + 3) ≤ n * (N * (K * K)) * (M + 3) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right n hP)
  have h2 : M + 3 ≤ n * (M + 3) := Nat.le_mul_of_pos_left _ hn
  nlinarith [h1, h2]

theorem time_out (r : Rc) (K N M : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hK : 1 ≤ K)
    (hN : 1 ≤ N) (hn : 1 ≤ r.un.length) (hS : r.S = []) (hcD : r.cD = []) (hcC : r.cC = [])
    (hcB : r.cB = []) (hD : r.D = [])
    (hM : tot r + r.un.length * (K * (N * K)) + r.Y.length + 6 * K + N + N * K + 2 + r.un.length
      ≤ M) :
    exactTime out (st r) ≤ 80 * r.un.length * N * (K * K) * (M + 3) := by
  have hM' := hM
  simp only [tot, hS, hcD, hcC, hcB, hD, huK, huN, List.length_nil, List.length_replicate] at hM'
  let G : ℕ → Tape.Store 23 := fun e =>
    st { r with Y := r.Y.drop (e * (N * K)), O := r.O ++ allPlanes e N K r.Y, cA := [] }
  have e0 : st { r with cA := r.un } = Function.update (G 0) 10 r.un := by
    simp only [G, upd_10, Nat.zero_mul, List.drop_zero, allPlanes, List.range_zero,
      List.flatMap_nil, List.append_nil]
  simp only [out, exactTime_seq, run_prim, Prim.apply, st_4, upd_10]
  rw [e0]
  refine le_trans (Nat.add_le_add (tPst _ _ (M := M) ?_) (time_loopG 10 eBody G r.un
    (fun e _ w => ?_) M (70 * N * (K * K) * (M + 3)) (fun e he => ?_) (fun e he => ?_))) ?_
  · simp only [tot, hS, hcD, hcC, hcB, hD, huK, huN, List.length_nil, List.length_replicate]
    linarith only [hM', Nat.zero_le (N * K), Nat.zero_le (r.un.length * (K * (N * K)))]
  · simp only [G, upd_10]
    rw [eBody, run_seq, run_elem _ K N ?_ ?_ ?_ ?_ ?_, run_dropRow _ K ?_ ?_]
    · simp only [huN, rep, List.length_replicate, List.drop_drop, allPlanes, List.range_succ,
        List.flatMap_append, List.flatMap_singleton, List.append_assoc, hcB, hD, hcC, Nat.succ_mul,
        Nat.add_comm (N * K) (e * (N * K))]
    all_goals simp [huK, huN, hS, hcD, hcC]
  · simp only [G, upd_10]
    refine (maxLen_st _).trans ?_
    have h1 := length_allPlanes_le K hK N r.Y e
    have h2 := Nat.mul_le_mul_right (K * (N * K)) he.le
    have h3 := length_drop_le' r.Y (e * (N * K))
    have h4 := length_drop_le' r.un e
    simp only [tot, hS, hcD, hcC, hcB, hD, huK, huN, List.length_nil, List.length_replicate,
      List.length_append]
    linarith only [hM', h1, h2, h3, h4, Nat.zero_le (N * K), Nat.zero_le (K * (N * K)),
      Nat.zero_le (e * (K * (N * K)))]
  · simp only [G, upd_10]
    refine time_eBody _ K N M (by simpa using huK) (by simpa using huN) hK hN (by simpa using hS)
      (by simpa using hcD) (by simpa using hcC) (by simpa using hcB) (by simpa using hD) ?_
    have h1 := length_allPlanes_le K hK N r.Y e
    have h2 := Nat.mul_le_mul_right (K * (N * K)) (show e + 1 ≤ r.un.length by omega)
    have h3 := length_drop_le' r.Y (e * (N * K))
    have h4 := length_drop_le' r.un (e + 1)
    simp only [Nat.succ_mul] at h2
    simp only [tot, hS, hcD, hcC, hcB, hD, huK, huN, List.length_nil, List.length_replicate,
      List.length_append]
    linarith only [hM', h1, h2, h3, h4, Nat.zero_le (N * K), Nat.zero_le (K * (N * K)),
      Nat.zero_le (e * (K * (N * K)))]
  · exact arith_out _ N K M hn hN hK

/-! ### The mask phase -/

theorem maxLen_prim_le (p : Prim 23) (s : Tape.Store 23) {L : ℕ} (h : maxLen s ≤ L) :
    maxLen (run (.prim p) s) ≤ L + 1 := by
  rw [run_prim]
  have := Prim.maxLen_apply p s h
  have := grow_le p
  omega

/-- The rounds of the move loop of `mvK a b`. -/
theorem iter_mv {a b : Fin 23} (hca : (13 : Fin 23) ≠ a) (hcb : (13 : Fin 23) ≠ b) (hab : a ≠ b)
    (s : Tape.Store 23) (j : ℕ) :
    (roundStep 13 (.seq (.prim (.snocHead a b)) (.prim (.tail b))))^[j] s =
      Function.update (Function.update (Function.update s a (s a ++ (s b).take j)) b
        ((s b).drop j)) 13 ((s 13).drop j) := by
  have h := (SigabaNeo.Circuit.Ops.ConstTM.iter_loop 13
    (.seq (.prim (.snocHead a b)) (.prim (.tail b)))
    (fun p : List Bool × List Bool => Function.update (Function.update s a p.1) b p.2)
    (fun p => (p.1 ++ p.2.take 1, p.2.tail)) (fun _ => True)
    (fun p w _ => by
      funext t
      simp only [run_seq, run_prim, Prim.apply, Function.update_apply]
      split_ifs <;> simp_all)
    (fun _ _ => trivial) (s 13) (s a, s b) trivial j).2
  rw [iterate_move] at h
  have e : Function.update (Function.update (Function.update s a (s a)) b (s b)) 13 (s 13) = s := by
    simp
  rw [e] at h
  rw [h]

theorem time_mvK {a b : Fin 23} (hca : (13 : Fin 23) ≠ a) (hcb : (13 : Fin 23) ≠ b) (hab : a ≠ b)
    (s : Tape.Store 23) (M : ℕ) (hM : maxLen s + (s 6).length + 1 ≤ M) :
    exactTime (mvK a b) s ≤ 2 * M + 5 + (2 + (s 6).length * (2 * M + 4 + 2 * (2 * M + 5))) := by
  rw [mvK, exactTime_seq]
  have t1 := tP (.copy 13 6) s (M := M) (by omega)
  have h6 : (run (.prim (.copy 13 6)) s) 13 = s 6 := by simp [run_prim, Prim.apply]
  have t2 := tLoop 13 (.seq (.prim (.snocHead a b)) (.prim (.tail b))) (run (.prim (.copy 13 6)) s)
    M (2 * (2 * M + 5)) (fun j hj => ?_)
  · rw [h6] at t2
    omega
  rw [h6] at hj
  rw [iter_mv hca hcb hab, SigabaNeo.Circuit.Ops.ConstTM.tailAt_update]
  set s' := run (.prim (.copy 13 6)) s
  have ha : s' a = s a := by simp [s', run_prim, Prim.apply, Function.update_apply, hca.symm]
  have hb : s' b = s b := by simp [s', run_prim, Prim.apply, Function.update_apply, hcb.symm]
  have hm : maxLen s' ≤ maxLen s := by
    simp only [s', run_prim, Prim.apply]
    exact maxLen_update_le _ _ _ le_rfl (length_le_maxLen s 6)
  have hu : ∀ v : List Bool, v.length ≤ (s 6).length →
      maxLen (Function.update (Function.update (Function.update s' a (s' a ++ (s' b).take j)) b
        ((s' b).drop j)) 13 v) ≤ maxLen s + (s 6).length := by
    intro v hv
    refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ (maxLen_update_le _ _ _ (by omega) ?_)
      ?_) (by omega)
    · rw [ha, hb, List.length_append]
      have := length_le_maxLen s a
      have := List.length_take_le j (s b)
      omega
    · rw [hb]
      have := length_le_maxLen s b
      have := length_drop_le' (s b) j
      omega
  have h13 : (s' 13).length = (s 6).length := by rw [h6]
  refine ⟨(hu _ (by rw [List.length_drop, h13]; omega)).trans (by omega), ?_⟩
  set X := Function.update (Function.update (Function.update s' a (s' a ++ (s' b).take j)) b
    ((s' b).drop j)) 13 ((s' 13).drop j).tail
  have hX : maxLen X ≤ maxLen s + (s 6).length :=
    hu _ (by rw [List.length_tail, List.length_drop, h13]; omega)
  rw [exactTime_seq]
  have r1 := tP (.snocHead a b) X (M := M) (by omega)
  have r2 := tP (.tail b) (run (.prim (.snocHead a b)) X) (M := M)
    ((maxLen_prim_le _ X hX).trans (by omega))
  omega

theorem run_mvK_le {a b : Fin 23} (hca : (13 : Fin 23) ≠ a) (hcb : (13 : Fin 23) ≠ b)
    (hab : a ≠ b) (s : Tape.Store 23) {L : ℕ} (hL : maxLen s ≤ L) :
    maxLen (run (mvK a b) s) ≤ L + (s 6).length := by
  rw [mvK, run_seq, run_loop_roundStep, iter_mv hca hcb hab]
  have hm : maxLen (run (.prim (.copy 13 6)) s) ≤ L := by
    simp only [run_prim, Prim.apply]
    exact maxLen_update_le _ _ _ hL ((length_le_maxLen s 6).trans hL)
  have ha : run (.prim (.copy 13 6)) s a = s a := by
    simp [run_prim, Prim.apply, Function.update_apply, hca.symm]
  have hb : run (.prim (.copy 13 6)) s b = s b := by
    simp [run_prim, Prim.apply, Function.update_apply, hcb.symm]
  refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ (maxLen_update_le _ _ _ (by omega) ?_) ?_)
    ?_
  · rw [ha, hb, List.length_append]
    have := (length_le_maxLen s a).trans hL
    have := List.length_take_le (s 6).length (s b)
    have := List.length_take_le (run (.prim (.copy 13 6)) s 13).length (s b)
    simp only [run_prim, Prim.apply, Function.update_self] at this ⊢
    omega
  · rw [hb]
    have := (length_le_maxLen s b).trans hL
    have := length_drop_le' (s b) (run (.prim (.copy 13 6)) s 13).length
    omega
  · simp

theorem mvK_6 {a b : Fin 23} (ha : a ≠ 6) (hb : b ≠ 6) (hca : (13 : Fin 23) ≠ a)
    (hcb : (13 : Fin 23) ≠ b) (hab : a ≠ b) (s : Tape.Store 23) : run (mvK a b) s 6 = s 6 := by
  rw [mvK, run_seq, run_loop_roundStep, iter_mv hca hcb hab]
  simp [run_prim, Prim.apply, Function.update_apply, ha.symm, hb.symm]

/-- The time of `mvK`. -/
def tmv (M K : ℕ) : ℕ := 2 * M + 5 + (2 + K * (2 * M + 4 + 2 * (2 * M + 5)))

theorem time_maskBody (s : Tape.Store 23) (M : ℕ) (hM : maxLen s + 2 * (s 6).length + 4 ≤ M) :
    exactTime maskBody s ≤ 2 * tmv M (s 6).length + 3 * (2 * M + 5) + 1 := by
  set K := (s 6).length
  have hs := le_refl (maxLen s)
  rw [maskBody, exactTime_seq, exactTime_seq, exactTime_seq, exactTime_seq]
  set s1 := run (mvK 16 3) s
  have m1 : maxLen s1 ≤ maxLen s + K := run_mvK_le (by decide) (by decide) (by decide) s hs
  have k1 : s1 6 = s 6 := mvK_6 (by decide) (by decide) (by decide) (by decide) (by decide) s
  have t1 := time_mvK (a := 16) (b := 3) (by decide) (by decide) (by decide) s M (by omega)
  set s2 := run (.prim (.eq 16 6 17)) s1
  have m2 : maxLen s2 ≤ maxLen s + K + 1 := maxLen_prim_le _ _ m1
  have k2 : s2 6 = s 6 := by simp [s2, run_prim, Prim.apply, k1]
  have t2 := tP (.eq 16 6 17) s1 (M := M) (by omega)
  set s3 := run (.ifBit 17 (.prim (.carry MaskTM.zeroOp 16 6)) (.prim (.carry MaskTM.keepA 16 6))) s2
  have m3 : maxLen s3 ≤ maxLen s + K + 2 := by
    simp only [s3, run_ifBit]
    split_ifs
    · exact maxLen_prim_le _ _ m2
    · exact maxLen_prim_le _ _ m2
  have k3 : s3 6 = s 6 := by
    simp only [s3, run_ifBit]
    split_ifs <;> simp [run_prim, Prim.apply, k2]
  have t3 : exactTime (.ifBit 17 (.prim (.carry MaskTM.zeroOp 16 6))
      (.prim (.carry MaskTM.keepA 16 6))) s2 ≤ 1 + (2 * M + 5) := by
    rw [exactTime_ifBit]
    split_ifs
    · have := tP (.carry MaskTM.zeroOp 16 6) s2 (M := M) (by omega); omega
    · have := tP (.carry MaskTM.keepA 16 6) s2 (M := M) (by omega); omega
  have t4 := time_mvK (a := 18) (b := 16) (by decide) (by decide) (by decide) s3 M (by
    rw [k3]; omega)
  rw [k3] at t4
  have m4 : maxLen (run (mvK 18 16) s3) ≤ maxLen s + K + 2 + K := by
    have := run_mvK_le (a := 18) (b := 16) (by decide) (by decide) (by decide) s3 m3
    rw [k3] at this
    exact this
  have t5 := tP (.clear 17) (run (mvK 18 16) s3) (M := M) (by omega)
  have t1' : exactTime (mvK 16 3) s ≤ tmv M K := t1
  have t4' : exactTime (mvK 18 16) s3 ≤ tmv M K := t4
  clear t1 t4
  omega

theorem length_flatMap_const {α : Type} (f : α → List Bool) (K : ℕ) (hf : ∀ x, (f x).length = K)
    (l : List α) : (l.flatMap f).length = l.length * K := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, hf, ih, Nat.succ_mul, Nat.add_comm]

theorem length_drop_le'' {α : Type} (l : List α) (n : ℕ) : (l.drop n).length ≤ l.length :=
  (List.drop_sublist _ _).length_le

theorem arith_row (N K M : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    2 * M + 5 + (2 + N * (2 * M + 4 + (2 * tmv M K + 3 * (2 * M + 5) + 1))) ≤
      26 * N * K * (M + 3) := by
  unfold tmv
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  ring_nf
  nlinarith [Nat.zero_le (N * K * M), Nat.zero_le (N * M), Nat.zero_le (K * M), Nat.zero_le (N * K)]

theorem time_maskRow (r : Rc) (K N M : ℕ) (ys : List ℕ) (rest : List Bool)
    (hys : ys.length = r.uN.length) (hv : ∀ v ∈ ys, v < 2 ^ K)
    (hx : r.x = ys.flatMap (Component.bitsBE K) ++ rest) (huK : r.uK = rep K) (huN : r.uN = rep N)
    (hWd : r.Wd = []) (hR : r.R = []) (hcD : r.cD = []) (hcC : r.cC = []) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (hM : tot r + N * K + N + 2 * K + 4 ≤ M) :
    exactTime maskRow (st r) ≤ 26 * N * K * (M + 3) := by
  have hN' : r.uN.length = N := by rw [huN, List.length_replicate]
  have hM' := hM
  simp only [tot, hWd, hR, hcD, hcC, huK, huN, List.length_nil, List.length_replicate] at hM'
  have hxl : r.x.length = ys.length * K + rest.length := by
    rw [hx, List.length_append, length_flatMap_const _ K (fun _ => Component.length_bitsBE _ _)]
  rw [hys, hN'] at hxl
  let G : ℕ → Tape.Store 23 := fun j =>
    st { r with x := (ys.drop j).flatMap (Component.bitsBE K) ++ rest,
                Y := r.Y ++ (ys.take j).flatMap (mkw K), cC := [] }
  have e0 : st { r with cC := r.uN } = Function.update (G 0) 12 r.uN := by
    simp only [G, upd_12, List.drop_zero, List.take_zero, List.flatMap_nil, List.append_nil, ← hx]
  simp only [maskRow, exactTime_seq, run_prim, Prim.apply, st_5, upd_12]
  rw [e0]
  have hlen : ∀ j, ((ys.drop j).flatMap (Component.bitsBE K) ++ rest).length ≤ r.x.length ∧
      (r.Y ++ (ys.take j).flatMap (mkw K)).length ≤ r.Y.length + N * K := by
    intro j
    rw [List.length_append, List.length_append,
      length_flatMap_const _ K (fun _ => Component.length_bitsBE _ _),
      length_flatMap_const _ K (fun _ => length_mkw _ _)]
    have h1 := Nat.mul_le_mul_right K (length_drop_le'' ys j)
    have h2 := Nat.mul_le_mul_right K (((List.take_sublist j ys).length_le).trans
      (le_of_eq (hys.trans hN')))
    rw [hys, hN'] at h1
    constructor <;> omega
  refine le_trans (Nat.add_le_add (tPst _ _ (M := M) ?_) (time_loopG 12 maskBody G r.uN
    (fun j hj w => ?_) M (2 * tmv M K + 3 * (2 * M + 5) + 1) (fun j hj => ?_) (fun j hj => ?_))) ?_
  · simp only [tot, hWd, hR, hcD, hcC, huK, huN, List.length_nil, List.length_replicate]
    linarith only [hM', Nat.zero_le (N * K)]
  · simp only [G, upd_12]
    rw [← hys] at hj
    rw [run_maskBody _ K ys[j] ((ys.drop (j + 1)).flatMap (Component.bitsBE K) ++ rest)
      (hv _ (List.getElem_mem hj)) ?_ ?_ ?_ ?_]
    · simp only [hcD, List.take_succ_eq_append_getElem hj, List.flatMap_append,
        List.flatMap_singleton, List.append_assoc]
    · simp only
      rw [List.drop_eq_getElem_cons hj, List.flatMap_cons, List.append_assoc]
    · simpa using huK
    · simpa using hWd
    · simpa using hR
  · simp only [G, upd_12]
    refine (maxLen_st _).trans ?_
    obtain ⟨h1, h2⟩ := hlen j
    have h3 := length_drop_le' r.uN j
    simp only [tot, hWd, hR, hcD, huK, huN, List.length_nil, List.length_replicate] at h3 ⊢
    linarith only [hM', h1, h2, h3]
  · simp only [G, upd_12]
    have := time_maskBody (st { r with x := (ys.drop j).flatMap (Component.bitsBE K) ++ rest,
                                       Y := r.Y ++ (ys.take j).flatMap (mkw K),
                                       cC := r.uN.drop (j + 1) }) M ?_
    · simpa [huK] using this
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (maxLen_st _) _) _) ?_
    obtain ⟨h1, h2⟩ := hlen j
    have h3 := length_drop_le' r.uN (j + 1)
    simp only [tot, st_6, hWd, hR, hcD, huK, huN, List.length_nil, List.length_replicate] at h3 ⊢
    linarith only [hM', h1, h2, h3]
  · rw [hN']
    exact arith_row N K M hN hK

theorem arith_mask (n N K M : ℕ) (hn : 1 ≤ n) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    2 * M + 5 + (2 + n * (2 * M + 4 + 26 * N * K * (M + 3))) ≤ 30 * n * N * K * (M + 3) := by
  have hP : 1 ≤ N * K := Nat.mul_le_mul hN hK
  have h1 : n * (M + 3) ≤ n * (N * K) * (M + 3) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right n hP)
  have h2 : M + 3 ≤ n * (M + 3) := Nat.le_mul_of_pos_left _ hn
  nlinarith [h1, h2]

theorem time_mask (r : Rc) (K N M : ℕ) (xs : List ℕ) (rest : List Bool)
    (hxs : xs.length = r.un.length * N) (huN : r.uN = rep N) (hv : ∀ v ∈ xs, v < 2 ^ K)
    (hx : r.x = xs.flatMap (Component.bitsBE K) ++ rest)
    (huK : r.uK = rep K) (hWd : r.Wd = []) (hR : r.R = []) (hcD : r.cD = []) (hcC : r.cC = [])
    (hcB : r.cB = []) (hK : 1 ≤ K) (hN : 1 ≤ N) (hn : 1 ≤ r.un.length)
    (hM : tot r + r.un.length * (N * K) + r.un.length + N + 2 * K + 4 ≤ M) :
    exactTime mask (st r) ≤ 30 * r.un.length * N * K * (M + 3) := by
  have hM' := hM
  simp only [tot, hWd, hR, hcD, hcC, hcB, huK, huN, List.length_nil, List.length_replicate] at hM'
  have hxl : r.x.length = xs.length * K + rest.length := by
    rw [hx, List.length_append, length_flatMap_const _ K (fun _ => Component.length_bitsBE _ _)]
  let G : ℕ → Tape.Store 23 := fun e =>
    st { r with x := (xs.drop (e * N)).flatMap (Component.bitsBE K) ++ rest,
                Y := r.Y ++ (xs.take (e * N)).flatMap (mkw K), cB := [] }
  have e0 : st { r with cB := r.un } = Function.update (G 0) 11 r.un := by
    simp only [G, upd_11, Nat.zero_mul, List.drop_zero, List.take_zero, List.flatMap_nil,
      List.append_nil, ← hx]
  simp only [mask, exactTime_seq, run_prim, Prim.apply, st_4, upd_11]
  rw [e0]
  have hlen : ∀ e, ((xs.drop (e * N)).flatMap (Component.bitsBE K) ++ rest).length ≤ r.x.length ∧
      (r.Y ++ (xs.take (e * N)).flatMap (mkw K)).length ≤ r.Y.length + e * N * K := by
    intro e
    rw [List.length_append, List.length_append,
      length_flatMap_const _ K (fun _ => Component.length_bitsBE _ _),
      length_flatMap_const _ K (fun _ => length_mkw _ _), hxl]
    have h1 := Nat.mul_le_mul_right K (length_drop_le'' xs (e * N))
    have h2 := Nat.mul_le_mul_right K (List.length_take_le (e * N) xs)
    constructor <;> omega
  refine le_trans (Nat.add_le_add (tPst _ _ (M := M) ?_) (time_loopG 11 maskRow G r.un
    (fun e he w => ?_) M (26 * N * K * (M + 3)) (fun e he => ?_) (fun e he => ?_))) ?_
  · simp only [tot, hWd, hR, hcD, hcC, hcB, huK, huN, List.length_nil, List.length_replicate]
    linarith only [hM', Nat.zero_le (r.un.length * (N * K))]
  · simp only [G, upd_11]
    have hl : ((xs.drop (e * N)).take N).length = N := by
      rw [List.length_take, List.length_drop, hxs]
      have := Nat.mul_le_mul_right N (show e + 1 ≤ r.un.length by omega)
      rw [Nat.succ_mul] at this
      omega
    rw [run_maskRow _ K ((xs.drop (e * N)).take N)
      ((xs.drop ((e + 1) * N)).flatMap (Component.bitsBE K) ++ rest)
      ?_ (fun v hv' => hv v (List.mem_of_mem_drop (List.mem_of_mem_take hv'))) ?_ ?_ ?_ ?_ ?_]
    · simp [Nat.succ_mul, List.take_add, hcC]
    · simp [hl, huN]
    · simp only
      rw [← List.append_assoc, ← List.flatMap_append, Nat.succ_mul, ← List.drop_drop,
        List.take_append_drop]
    · simpa using huK
    · simpa using hWd
    · simpa using hR
    · simpa using hcD
  · simp only [G, upd_11]
    refine (maxLen_st _).trans ?_
    obtain ⟨h1, h2⟩ := hlen e
    have h3 := length_drop_le' r.un e
    have h4 := Nat.mul_le_mul_right (N * K) he.le
    simp only [tot, hWd, hR, hcD, hcC, huK, huN, List.length_nil, List.length_replicate,
      List.length_append] at h1 h2 h3 ⊢
    linarith only [hM', h1, h2, h3, h4, Nat.zero_le (N * K), Nat.zero_le (e * N * K)]
  · simp only [G, upd_11]
    have hl : ((xs.drop (e * N)).take N).length = N := by
      rw [List.length_take, List.length_drop, hxs]
      have := Nat.mul_le_mul_right N (show e + 1 ≤ r.un.length by omega)
      rw [Nat.succ_mul] at this
      omega
    obtain ⟨h1, h2⟩ := hlen e
    have h3 := length_drop_le' r.un (e + 1)
    have h4 := Nat.mul_le_mul_right (N * K) (show e + 1 ≤ r.un.length by omega)
    refine time_maskRow _ K N M ((xs.drop (e * N)).take N)
      ((xs.drop ((e + 1) * N)).flatMap (Component.bitsBE K) ++ rest) (by simp [hl, huN])
      (fun v hv' => hv v (List.mem_of_mem_drop (List.mem_of_mem_take hv'))) ?_
      (by simpa using huK) (by simpa using huN) (by simpa using hWd) (by simpa using hR)
      (by simpa using hcD) (by simpa using hcC) hK hN ?_
    · simp only
      rw [← List.append_assoc, ← List.flatMap_append, Nat.succ_mul, ← List.drop_drop,
        List.take_append_drop]
    · simp only [tot, hWd, hR, hcD, hcC, huK, huN, List.length_nil, List.length_replicate,
        List.length_append] at h1 h2 h3 ⊢
      simp only [Nat.succ_mul] at h4
      linarith only [hM', h1, h2, h3, h4, Nat.zero_le (N * K), Nat.zero_le (e * N * K)]
  · exact arith_mask _ N K M hn hN hK

/-! ### The idle phase, the unary words and the final line -/

theorem time_idle (r : Rc) (M : ℕ) (hcA : r.cA = []) (hM : tot r + 2 * r.O.length ≤ M) :
    exactTime idle (st r) ≤ 2 * M + 5 + (2 + r.O.length * (4 * M + 9)) := by
  have hM' := hM
  simp only [tot, hcA, List.length_nil] at hM'
  simp only [idle, exactTime_seq, run_prim, Prim.apply, st_19, upd_10]
  refine le_trans (Nat.add_le_add (tPst _ _ (M := M) ?_) (tLst _ _ _ (M := M) ?_)) ?_
  · simp only [tot, hcA, List.length_nil]; linarith only [hM']
  · simp only [tot, st_10]; linarith only [hM']
  · simp only [st_10, le_refl]

theorem lower_idle (r : Rc) : r.O.length * (2 * r.O.length + 4) ≤ exactTime idle (st r) := by
  have hg := maxGe_of_preserves (c := 19) idle rfl (by
    simp [idle, skip, Prog.Preserves, Prim.writes]) (st r)
  refine le_trans ?_ (cnt_le_exactTime _ _ hg)
  simp only [idle, RotBlocksTM.cnt_seq, st_19, run_prim, Prim.apply, upd_10]
  have := RotBlocksTM.cnt_loop_ge r.O.length 10 skip (st { r with cA := r.O })
  simp only [st_10] at this
  omega

theorem time_unary3 (a0 a1 a2 x : List Bool) :
    exactTime unary3 (st (r0 a0 a1 a2 x)) ≤
      20 * (a0.length + a1.length + a2.length + bitsVal a0 + bitsVal a1 + bitsVal a2 + 3) *
        (a0.length + a1.length + a2.length + x.length + bitsVal a0 + bitsVal a1 + bitsVal a2 + 1) := by
  set B := a0.length + a1.length + a2.length + x.length + bitsVal a0 + bitsVal a1 + bitsVal a2
  have e1 : run (unaryB 0 7 8 4 9) (st (r0 a0 a1 a2 x)) =
      st { r0 a0 a1 a2 x with un := rep (bitsVal a0) } := by
    rw [run_unaryB (src := 0) (rem := 7) (cnt := 8) (dst := 4) (tmp := 9) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) _ rfl rfl rfl rfl, st_0, upd_4]
    rfl
  have e2 : run (unaryB 1 7 8 5 9) (st { r0 a0 a1 a2 x with un := rep (bitsVal a0) }) =
      st { r0 a0 a1 a2 x with un := rep (bitsVal a0), uN := rep (bitsVal a1) } := by
    rw [run_unaryB (src := 1) (rem := 7) (cnt := 8) (dst := 5) (tmp := 9) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) _ rfl rfl rfl rfl, st_1, upd_5]
    rfl
  rw [unary3, exactTime_seq, exactTime_seq, e1, e2]
  have b1 : maxLen (st (r0 a0 a1 a2 x)) ≤ B :=
    (maxLen_st _).trans (by simp only [tot, r0, List.length_nil]; omega)
  have b2 : maxLen (st { r0 a0 a1 a2 x with un := rep (bitsVal a0) }) ≤ B :=
    (maxLen_st _).trans (by simp only [tot, r0, List.length_nil, List.length_replicate]; omega)
  have b3 : maxLen (st { r0 a0 a1 a2 x with un := rep (bitsVal a0), uN := rep (bitsVal a1) }) ≤ B :=
    (maxLen_st _).trans (by simp only [tot, r0, List.length_nil, List.length_replicate]; omega)
  have t1 := (exactTime_le_cnt _ _ (maxLe_unaryB (src := 0) (rem := 7) (cnt := 8) (dst := 4)
    (tmp := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl b1 (by simp [st, r0]; omega))).trans
    (cnt_unaryB_le (src := 0) (rem := 7) (cnt := 8) (dst := 4) (tmp := 9) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ rfl rfl rfl rfl B)
  have t2 := (exactTime_le_cnt _ _ (maxLe_unaryB (src := 1) (rem := 7) (cnt := 8) (dst := 5)
    (tmp := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl b2 (by simp [st, r0]; omega))).trans
    (cnt_unaryB_le (src := 1) (rem := 7) (cnt := 8) (dst := 5) (tmp := 9) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ rfl rfl rfl rfl B)
  have t3 := (exactTime_le_cnt _ _ (maxLe_unaryB (src := 2) (rem := 7) (cnt := 8) (dst := 6)
    (tmp := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl b3 (by simp [st, r0]; omega))).trans
    (cnt_unaryB_le (src := 2) (rem := 7) (cnt := 8) (dst := 6) (tmp := 9) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ rfl rfl rfl rfl B)
  have q0 : (r0 a0 a1 a2 x).a0 = a0 := rfl
  have q1 : (r0 a0 a1 a2 x).a1 = a1 := rfl
  have q2 : (r0 a0 a1 a2 x).a2 = a2 := rfl
  have t1' := t1.trans (le_of_eq rfl : _ ≤ 20 * (a0.length + bitsVal a0 + 1) * (B + 1))
  have t2' := t2.trans (le_of_eq rfl : _ ≤ 20 * (a1.length + bitsVal a1 + 1) * (B + 1))
  have t3' := t3.trans (le_of_eq rfl : _ ≤ 20 * (a2.length + bitsVal a2 + 1) * (B + 1))
  clear t1 t2 t3
  nlinarith

theorem time_finB (r : Rc) (M : ℕ) (hM : tot r ≤ M) : exactTime finB (st r) ≤ 7 * (2 * (M + 7) + 3) := by
  unfold finB
  exact (exactTime_line_le _ _ _ (L := M) ((maxLen_st r).trans hM)).trans (by simp)

/-! ### The whole program -/

theorem length_digitsW (n N K : ℕ) (xs : List ℕ) (hK : 1 ≤ K) :
    (digitsW n N K xs).length = n * (K * (N * K)) := by
  unfold digitsW
  rw [List.length_flatMap]
  simp only [List.length_flatMap, List.length_append, List.length_replicate, List.length_singleton,
    Nat.sub_add_cancel hK, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]

set_option maxHeartbeats 4000000 in
theorem prog_bounds (a0 a1 a2 : List Bool) (xs : List ℕ)
    (hxs : xs.length = bitsVal a0 * bitsVal a1) (hv : ∀ v ∈ xs, v < 2 ^ bitsVal a2)
    (hn : 1 ≤ bitsVal a0) (hN : 1 ≤ bitsVal a1) (hK : 1 ≤ bitsVal a2) :
    bitsVal a0 * (bitsVal a2 * (bitsVal a1 * bitsVal a2)) *
        (2 * (bitsVal a0 * (bitsVal a2 * (bitsVal a1 * bitsVal a2))) + 4) ≤
      exactTime prog (st (r0 a0 a1 a2 (xs.flatMap (Component.bitsBE (bitsVal a2))))) ∧
    exactTime prog (st (r0 a0 a1 a2 (xs.flatMap (Component.bitsBE (bitsVal a2))))) ≤
      200 * (a0.length + a1.length + a2.length +
        20 * (bitsVal a0 * (bitsVal a2 * (bitsVal a1 * bitsVal a2))) + 3) *
      (a0.length + a1.length + a2.length +
        20 * (bitsVal a0 * (bitsVal a2 * (bitsVal a1 * bitsVal a2))) + 3) := by
  set n := bitsVal a0
  set N := bitsVal a1
  set K := bitsVal a2
  set Q := n * (K * (N * K)) with hQ
  set M := a0.length + a1.length + a2.length + 20 * Q with hMdef
  have hX : (xs.flatMap (Component.bitsBE K)).length = n * (N * K) := by
    rw [length_flatMap_const _ K (fun _ => Component.length_bitsBE _ _), hxs, Nat.mul_assoc]
  have hY : (xs.flatMap (mkw K)).length = n * (N * K) := by
    rw [length_flatMap_const _ K (fun _ => length_mkw _ _), hxs, Nat.mul_assoc]
  have hO : (allPlanes n N K (xs.flatMap (mkw K))).length = Q := by
    rw [allPlanes_eq n N K xs hxs, length_digitsW n N K xs hK]
  have hNK : 1 ≤ N * K := Nat.mul_le_mul hN hK
  have hKNK : 1 ≤ K * (N * K) := Nat.mul_le_mul hK hNK
  have qn : n ≤ Q := Nat.le_mul_of_pos_right n hKNK
  have qKNK : K * (N * K) ≤ Q := Nat.le_mul_of_pos_left _ hn
  have qNK : N * K ≤ Q := (Nat.le_mul_of_pos_left _ hK).trans qKNK
  have qN : N ≤ Q := (Nat.le_mul_of_pos_right N hK).trans qNK
  have qK : K ≤ Q := (Nat.le_mul_of_pos_left K hN).trans qNK
  have qnNK : n * (N * K) ≤ Q := Nat.mul_le_mul_left n (Nat.le_mul_of_pos_left _ hK)
  have q1 : 1 ≤ Q := hn.trans qn
  have e2 : run mask (st (r1 a0 a1 a2 (xs.flatMap (Component.bitsBE K)))) =
      st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                               Y := xs.flatMap (mkw K) } := by
    rw [run_mask _ K N xs [] ?_ ?_ hv ?_ ?_ ?_ ?_ ?_ ?_]
    · simp [r1, r0, n, N, K]
    all_goals simp [r1, r0, hxs, n, N, K]
  have e3 : run out (st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                               Y := xs.flatMap (mkw K) }) =
      st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                               O := allPlanes n N K (xs.flatMap (mkw K)) } := by
    rw [run_out _ K N ?_ ?_ ?_ ?_ ?_ ?_ ?_]
    · simp only [r0, rep, List.length_replicate, List.nil_append]
      rw [List.drop_eq_nil_of_le (by rw [hY])]
    all_goals simp [r0]
  have e4 : run idle (st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                                O := allPlanes n N K (xs.flatMap (mkw K)) }) =
      st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                               O := allPlanes n N K (xs.flatMap (mkw K)) } := by
    rw [run_idle _ rfl]
    rfl
  have hsplit := congrArg id (show exactTime prog (st (r0 a0 a1 a2 (xs.flatMap (Component.bitsBE K)))) =
      exactTime unary3 (st (r0 a0 a1 a2 (xs.flatMap (Component.bitsBE K)))) +
      (exactTime mask (st (r1 a0 a1 a2 (xs.flatMap (Component.bitsBE K)))) +
      (exactTime out (st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                               Y := xs.flatMap (mkw K) }) +
      (exactTime idle (st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                                O := allPlanes n N K (xs.flatMap (mkw K)) }) +
      exactTime finB (st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                                O := allPlanes n N K (xs.flatMap (mkw K)) })))) by
    simp only [prog, partA, exactTime_seq, run_seq]
    rw [run_unary3, e2, e3, e4]
    simp only [Nat.add_assoc])
  simp only [id] at hsplit
  rw [hsplit]
  have l1 := lower_idle { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                              O := allPlanes n N K (xs.flatMap (mkw K)) }
  simp only [hO] at l1
  refine ⟨by omega, ?_⟩
  have t1 := (time_unary3 a0 a1 a2 (xs.flatMap (Component.bitsBE K))).trans
    (le_of_eq (by rw [hX]) : _ ≤ 20 * (a0.length + a1.length + a2.length + n + N + K + 3) *
      (a0.length + a1.length + a2.length + n * (N * K) + n + N + K + 1))
  have t2 := (time_mask (r1 a0 a1 a2 (xs.flatMap (Component.bitsBE K))) K N M xs []
    (by simp [r1, r0, hxs, n]) (by simp [r1, N]) hv (by simp [r1, r0]) (by simp [r1, K])
    (by simp [r1, r0]) (by simp [r1, r0]) (by simp [r1, r0]) (by simp [r1, r0]) (by simp [r1, r0])
    hK hN (by simp [r1, r0, n]; exact hn) (by
      simp only [tot, r1, r0, rep, List.length_replicate, List.length_nil, hX]
      linarith only [qn, qN, qK, qnNK, q1, hMdef])).trans
    (le_of_eq (by simp [r1, n]) : _ ≤ 30 * n * N * K * (M + 3))
  have t3 := (time_out { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                             Y := xs.flatMap (mkw K) } K N M rfl rfl hK hN
    (by simp only [r0, rep, List.length_replicate]; exact hn) rfl rfl rfl rfl rfl (by
      simp only [tot, r0, rep, List.length_replicate, List.length_nil, hY]
      linarith only [qn, qN, qK, qnNK, q1, qKNK, qNK, hQ, hMdef])).trans
    (le_of_eq (by simp [r0]) : _ ≤ 80 * n * N * (K * K) * (M + 3))
  have t4 := (time_idle { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                              O := allPlanes n N K (xs.flatMap (mkw K)) } M rfl (by
      simp only [tot, r0, rep, List.length_replicate, List.length_nil, hO]
      linarith only [qn, qN, qK, q1, hMdef])).trans
    (le_of_eq (by simp only [hO]) : _ ≤ 2 * M + 5 + (2 + Q * (4 * M + 9)))
  have t5 := time_finB { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                             O := allPlanes n N K (xs.flatMap (mkw K)) } M (by
      simp only [tot, r0, rep, List.length_replicate, List.length_nil, hO]
      linarith only [qn, qN, qK, q1, hMdef])
  -- every factor is at most `M + 3`
  have hB : a0.length + a1.length + a2.length + n * (N * K) + n + N + K + 1 ≤ M + 3 := by
    linarith only [qn, qN, qK, qnNK, hMdef]
  have hA3 : a0.length + a1.length + a2.length + n + N + K + 3 ≤ M + 3 := by
    linarith only [qn, qN, qK, q1, hMdef]
  have u1 := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hA3) hB
  have hnNK : n * N * K ≤ M + 3 := by
    have : n * N * K = n * (N * K) := Nat.mul_assoc _ _ _
    linarith only [this, qnNK, hMdef]
  have u2 := Nat.mul_le_mul_right (M + 3) (Nat.mul_le_mul_left 30 hnNK)
  have hQ' : n * N * (K * K) ≤ M + 3 := by
    have : n * N * (K * K) = Q := by rw [hQ]; ring
    linarith only [this, hMdef]
  have u3 := Nat.mul_le_mul_right (M + 3) (Nat.mul_le_mul_left 80 hQ')
  have u4 := Nat.mul_le_mul (show Q ≤ M + 3 by linarith only [hMdef]) (show 4 * M + 9 ≤ 4 * (M + 3)
    by omega)
  linarith [u1, u2, u3, u4, t1, t2, t3, t4, t5, Nat.zero_le (M * M)]

end GDecTM

end SigabaNeo.Circuit.RingOps
