import SigabaNeoStd.Circuit.RingOps.Impl.RingGInvTRun
import SigabaNeoStd.Circuit.RingOps.Impl.RingGDecTime

/-!
# The running time of the `GInvT` program

Upper bounds on the exact time of the phases of `SigabaNeoStd.Circuit.RingOps.Impl.RingGInvTRun`, from the bounds of
`SigabaNeoStd.Circuit.RingOps.Impl.RingGDecTime`, and the lower bound of the idle phase.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.BranchGate Cslib Turing

namespace GInvTTM

open RotBlocksTM (rep)
open GDecTM

theorem time_swapYT (r : Rc) (M : ℕ) (hM : tot r + r.Y.length + r.T.length ≤ M) :
    exactTime swapYT (st r) ≤ 4 * (2 * M + 5) := by
  have hM' := hM
  simp only [tot] at hM'
  simp only [swapYT, exactTime_seq, run_prim, Prim.apply, st_18, upd_22, st_21, upd_18, st_22,
    upd_21]
  refine le_trans (Nat.add_le_add (tPst _ _ (M := M) ?_) (Nat.add_le_add (tPst _ _ (M := M) ?_)
    (Nat.add_le_add (tPst _ _ (M := M) ?_) (tPst _ _ (M := M) ?_)))) (by omega)
  all_goals simp only [tot]
  all_goals linarith only [hM']

theorem time_mvYT (r : Rc) (M : ℕ) (hT : r.T = []) (hM : tot r + r.Y.length ≤ M) :
    exactTime mvYT (st r) ≤ 2 * (2 * M + 5) := by
  have hM' := hM
  simp only [tot, hT, List.length_nil] at hM'
  simp only [mvYT, exactTime_seq, run_prim, Prim.apply, st_18, upd_21]
  refine le_trans (Nat.add_le_add (tPst _ _ (M := M) ?_) (tPst _ _ (M := M) ?_)) (by omega)
  all_goals simp only [tot, hT, List.length_nil]
  all_goals linarith only [hM']

theorem arith_cBody (N K M : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    70 * N * (K * K) * (M + 3) + (4 * (2 * M + 5) + (70 * N * (K * K) * (M + 3) +
      4 * (2 * M + 5))) ≤ 160 * N * (K * K) * (M + 3) := by
  have hP : 1 ≤ N * (K * K) := Nat.mul_le_mul hN (Nat.mul_le_mul hK hK)
  have h1 : M + 3 ≤ N * (K * K) * (M + 3) := Nat.le_mul_of_pos_left _ hP
  nlinarith [h1]

theorem time_cBody (r : Rc) (K N M : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hK : 1 ≤ K)
    (hN : 1 ≤ N) (hS : r.S = []) (hcD : r.cD = []) (hcC : r.cC = []) (hcB : r.cB = [])
    (hD : r.D = [])
    (hM : tot r + 2 * (K * (N * K)) + r.Y.length + r.T.length + 6 * K + N + N * K + 2 ≤ M) :
    exactTime cBody (st r) ≤ 160 * N * (K * K) * (M + 3) := by
  have hM' := hM
  simp only [tot, hS, hcD, hcC, hcB, hD, huK, huN, List.length_nil, List.length_replicate] at hM'
  have p1 := length_planes_le K hK N r.Y
  have p2 := length_planes_le K hK N r.T
  have d1 := length_drop_le' r.Y (N * K)
  have d2 := length_drop_le' r.T (N * K)
  have z1 := Nat.zero_le (K * (N * K))
  have z2 := Nat.zero_le (N * K)
  rw [cBody, exactTime_seq, run_eBody _ K N huK huN hS hcD hcC, exactTime_seq, run_swapYT,
    exactTime_seq, run_eBody _ K N (by simpa using huK) (by simpa using huN) (by simpa using hS)
      (by simpa using hcD) (by simpa using hcC)]
  refine le_trans (Nat.add_le_add (time_eBody r K N M huK huN hK hN hS hcD hcC hcB hD ?_)
    (Nat.add_le_add (time_swapYT _ M ?_) (Nat.add_le_add (time_eBody _ K N M (by simpa using huK)
      (by simpa using huN) hK hN (by simpa using hS) (by simpa using hcD) (by simpa using hcC)
      rfl rfl ?_) (time_swapYT _ M ?_)))) (arith_cBody N K M hN hK)
  · linarith only [hM, z1]
  · simp only [tot, hS, hcD, hcC, hcB, hD, huK, huN, List.length_nil, List.length_replicate,
      List.length_append]
    linarith only [hM', p1, d1, z1, z2]
  · simp only [tot, hS, hcD, hcC, hcB, hD, huK, huN, List.length_nil, List.length_replicate,
      List.length_append]
    linarith only [hM', p1, d1, z1, z2]
  · have p3 := length_planes_le K hK N r.T
    simp only [tot, hS, hcD, hcC, hcB, hD, huK, huN, List.length_nil, List.length_replicate,
      List.length_append]
    linarith only [hM', p1, p3, d1, d2, z1, z2]

theorem length_colPlanes_le (K : ℕ) (hK : 1 ≤ K) (N : ℕ) (Y T : List Bool) :
    ∀ e, (colPlanes e N K Y T).length ≤ e * (2 * (K * (N * K)))
  | 0 => by simp [colPlanes]
  | e + 1 => by
    have := length_colPlanes_le K hK N Y T e
    have := length_planes_le K hK N (Y.drop (e * (N * K)))
    have := length_planes_le K hK N (T.drop (e * (N * K)))
    simp only [colPlanes, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append] at this ⊢
    rw [Nat.succ_mul]
    simp only [colPlanes] at *
    omega

theorem arith_outT (n N K M : ℕ) (hn : 1 ≤ n) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    2 * M + 5 + (2 + n * (2 * M + 4 + 160 * N * (K * K) * (M + 3))) ≤
      170 * n * N * (K * K) * (M + 3) := by
  have hP : 1 ≤ N * (K * K) := Nat.mul_le_mul hN (Nat.mul_le_mul hK hK)
  have h1 : n * (M + 3) ≤ n * (N * (K * K)) * (M + 3) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right n hP)
  have h2 : M + 3 ≤ n * (M + 3) := Nat.le_mul_of_pos_left _ hn
  nlinarith [h1, h2]

theorem time_outT (r : Rc) (K N M : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hK : 1 ≤ K)
    (hN : 1 ≤ N) (hn : 1 ≤ r.un.length) (hS : r.S = []) (hcD : r.cD = []) (hcC : r.cC = [])
    (hcB : r.cB = []) (hD : r.D = []) (hU : r.U = [])
    (hM : tot r + r.un.length * (2 * (K * (N * K))) + r.Y.length + r.T.length + 6 * K + N +
      N * K + 2 + r.un.length ≤ M) :
    exactTime outT (st r) ≤ 170 * r.un.length * N * (K * K) * (M + 3) := by
  have hM' := hM
  simp only [tot, hS, hcD, hcC, hcB, hD, hU, huK, huN, List.length_nil,
    List.length_replicate] at hM'
  let G : ℕ → Tape.Store 23 := fun e =>
    st { r with Y := r.Y.drop (e * (N * K)), T := r.T.drop (e * (N * K)),
                O := r.O ++ colPlanes e N K r.Y r.T, cA := [] }
  have e0 : st { r with cA := r.un } = Function.update (G 0) 10 r.un := by
    simp only [G, upd_10, Nat.zero_mul, List.drop_zero, colPlanes, List.range_zero,
      List.flatMap_nil, List.append_nil]
  simp only [outT, exactTime_seq, run_prim, Prim.apply, st_4, upd_10]
  rw [e0]
  refine le_trans (Nat.add_le_add (tPst _ _ (M := M) ?_) (time_loopG 10 cBody G r.un
    (fun e _ w => ?_) M (160 * N * (K * K) * (M + 3)) (fun e he => ?_) (fun e he => ?_))) ?_
  · simp only [tot, hS, hcD, hcC, hcB, hD, hU, huK, huN, List.length_nil, List.length_replicate]
    linarith only [hM', Nat.zero_le (N * K), Nat.zero_le (r.un.length * (2 * (K * (N * K))))]
  · simp only [G, upd_10]
    rw [run_cBody _ K N (by simpa using huK) (by simpa using huN) (by simpa using hS)
      (by simpa using hcD) (by simpa using hcC)]
    simp only [List.drop_drop, colPlanes, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc, hcB, hD, hU, Nat.succ_mul]
  · simp only [G, upd_10]
    refine (maxLen_st _).trans ?_
    have h1 := length_colPlanes_le K hK N r.Y r.T e
    have h2 := Nat.mul_le_mul_right (2 * (K * (N * K))) he.le
    have h3 := length_drop_le' r.Y (e * (N * K))
    have h3' := length_drop_le' r.T (e * (N * K))
    have h4 := length_drop_le' r.un e
    simp only [tot, hS, hcD, hcC, hcB, hD, hU, huK, huN, List.length_nil, List.length_replicate,
      List.length_append]
    linarith only [hM', h1, h2, h3, h3', h4, Nat.zero_le (N * K), Nat.zero_le (K * (N * K)),
      Nat.zero_le (e * (2 * (K * (N * K))))]
  · simp only [G, upd_10]
    refine time_cBody _ K N M (by simpa using huK) (by simpa using huN) hK hN (by simpa using hS)
      (by simpa using hcD) (by simpa using hcC) (by simpa using hcB) (by simpa using hD) ?_
    have h1 := length_colPlanes_le K hK N r.Y r.T e
    have h2 := Nat.mul_le_mul_right (2 * (K * (N * K))) (show e + 1 ≤ r.un.length by omega)
    have h3 := length_drop_le' r.Y (e * (N * K))
    have h3' := length_drop_le' r.T (e * (N * K))
    have h4 := length_drop_le' r.un (e + 1)
    simp only [Nat.succ_mul] at h2
    simp only [tot, hS, hcD, hcC, hcB, hD, hU, huK, huN, List.length_nil, List.length_replicate,
      List.length_append]
    linarith only [hM', h1, h2, h3, h3', h4, Nat.zero_le (N * K), Nat.zero_le (K * (N * K)),
      Nat.zero_le (e * (2 * (K * (N * K))))]
  · exact arith_outT _ N K M hn hN hK

theorem length_digitsT (n N K : ℕ) (xs : List ℕ) (hK : 1 ≤ K) :
    (digitsT n N K xs).length = 2 * (n * (K * (N * K))) := by
  unfold digitsT
  simp only [List.length_flatMap, List.length_append, List.length_replicate, List.length_singleton,
    Nat.sub_add_cancel hK, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  ring

set_option maxHeartbeats 4000000 in
theorem prog_bounds (a0 a1 a2 : List Bool) (xs : List ℕ)
    (hxs : xs.length = 2 * (bitsVal a0 * bitsVal a1)) (hv : ∀ v ∈ xs, v < 2 ^ bitsVal a2)
    (hn : 1 ≤ bitsVal a0) (hN : 1 ≤ bitsVal a1) (hK : 1 ≤ bitsVal a2) :
    bitsVal a0 * (bitsVal a2 * (bitsVal a1 * bitsVal a2)) *
        (bitsVal a0 * (bitsVal a2 * (bitsVal a1 * bitsVal a2))) ≤
      exactTime prog (st (r0 a0 a1 a2 (xs.flatMap (Component.bitsBE (bitsVal a2))))) ∧
    exactTime prog (st (r0 a0 a1 a2 (xs.flatMap (Component.bitsBE (bitsVal a2))))) ≤
      500 * (a0.length + a1.length + a2.length +
        40 * (bitsVal a0 * (bitsVal a2 * (bitsVal a1 * bitsVal a2))) + 3) *
      (a0.length + a1.length + a2.length +
        40 * (bitsVal a0 * (bitsVal a2 * (bitsVal a1 * bitsVal a2))) + 3) := by
  set n := bitsVal a0
  set N := bitsVal a1
  set K := bitsVal a2
  set Q := n * (K * (N * K)) with hQ
  set M := a0.length + a1.length + a2.length + 40 * Q with hMdef
  set Y0 := (xs.take (n * N)).flatMap (mkw K)
  set Y1 := (xs.drop (n * N)).flatMap (mkw K)
  set X1 := (xs.drop (n * N)).flatMap (Component.bitsBE K)
  have hl0 : (xs.take (n * N)).length = n * N := by rw [List.length_take, hxs]; omega
  have hl1 : (xs.drop (n * N)).length = n * N := by rw [List.length_drop, hxs]; omega
  have hX : (xs.flatMap (Component.bitsBE K)).length = 2 * (n * (N * K)) := by
    rw [length_flatMap_const _ K (fun _ => Component.length_bitsBE _ _), hxs]; ring
  have hX1 : X1.length = n * (N * K) := by
    rw [length_flatMap_const _ K (fun _ => Component.length_bitsBE _ _), hl1, Nat.mul_assoc]
  have hY0 : Y0.length = n * (N * K) := by
    rw [length_flatMap_const _ K (fun _ => length_mkw _ _), hl0, Nat.mul_assoc]
  have hY1 : Y1.length = n * (N * K) := by
    rw [length_flatMap_const _ K (fun _ => length_mkw _ _), hl1, Nat.mul_assoc]
  have hO : (colPlanes n N K Y0 Y1).length = 2 * Q := by
    rw [colPlanes_eq n N K xs hxs, length_digitsT n N K xs hK]
  have hsplitX : xs.flatMap (Component.bitsBE K) = (xs.take (n * N)).flatMap (Component.bitsBE K) ++ X1 := by
    rw [← List.flatMap_append, List.take_append_drop]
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
      st { r0 a0 a1 a2 X1 with un := rep n, uN := rep N, uK := rep K, Y := Y0 } := by
    rw [run_mask _ K N (xs.take (n * N)) X1 ?_ ?_ (fun v hv' => hv v (List.mem_of_mem_take hv'))
      ?_ ?_ ?_ ?_ ?_ ?_]
    · simp [r1, r0, n, N, K, Y0]
    all_goals simp [r1, r0, hl0, hsplitX, n, N, K]
  have e3 : run mvYT (st { r0 a0 a1 a2 X1 with un := rep n, uN := rep N, uK := rep K,
                                               Y := Y0 }) =
      st { r0 a0 a1 a2 X1 with un := rep n, uN := rep N, uK := rep K, T := Y0 } := by
    rw [run_mvYT]
    rfl
  have e4 : run mask (st { r0 a0 a1 a2 X1 with un := rep n, uN := rep N, uK := rep K,
                                               T := Y0 }) =
      st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K, Y := Y1, T := Y0 } := by
    rw [run_mask _ K N (xs.drop (n * N)) [] ?_ ?_ (fun v hv' => hv v (List.mem_of_mem_drop hv'))
      ?_ ?_ ?_ ?_ ?_ ?_]
    · simp [r0, Y1]
    all_goals simp [r0, hl1, X1]
  have e5 : run swapYT (st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                                 Y := Y1, T := Y0 }) =
      st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K, Y := Y0, T := Y1 } := by
    rw [run_swapYT]
    rfl
  have e6 : run outT (st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                               Y := Y0, T := Y1 }) =
      st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                               O := colPlanes n N K Y0 Y1 } := by
    rw [run_outT _ K N ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_]
    · simp only [r0, rep, List.length_replicate, List.nil_append]
      rw [List.drop_eq_nil_of_le (by rw [hY0]), List.drop_eq_nil_of_le (by rw [hY1])]
    all_goals simp [r0]
  have e7 : run idle (st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                                O := colPlanes n N K Y0 Y1 }) =
      st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                               O := colPlanes n N K Y0 Y1 } := by
    rw [run_idle _ rfl]
    rfl
  have hsplit := congrArg id (show exactTime prog (st (r0 a0 a1 a2 (xs.flatMap (Component.bitsBE K)))) =
      exactTime unary3 (st (r0 a0 a1 a2 (xs.flatMap (Component.bitsBE K)))) +
      (exactTime mask (st (r1 a0 a1 a2 (xs.flatMap (Component.bitsBE K)))) +
      (exactTime mvYT (st { r0 a0 a1 a2 X1 with un := rep n, uN := rep N, uK := rep K,
                                                Y := Y0 }) +
      (exactTime mask (st { r0 a0 a1 a2 X1 with un := rep n, uN := rep N, uK := rep K,
                                                T := Y0 }) +
      (exactTime swapYT (st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                                  Y := Y1, T := Y0 }) +
      (exactTime outT (st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                                Y := Y0, T := Y1 }) +
      (exactTime idle (st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                                O := colPlanes n N K Y0 Y1 }) +
      exactTime finB (st { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                                O := colPlanes n N K Y0 Y1 }))))))) by
    simp only [prog, partA, exactTime_seq, run_seq]
    rw [run_unary3, e2, e3, e4, e5, e6, e7]
    simp only [Nat.add_assoc])
  simp only [id] at hsplit
  rw [hsplit]
  have l1 := lower_idle { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                              O := colPlanes n N K Y0 Y1 }
  simp only [hO] at l1
  refine ⟨by nlinarith [l1], ?_⟩
  have t1 := (time_unary3 a0 a1 a2 (xs.flatMap (Component.bitsBE K))).trans
    (le_of_eq (by rw [hX]) : _ ≤ 20 * (a0.length + a1.length + a2.length + n + N + K + 3) *
      (a0.length + a1.length + a2.length + 2 * (n * (N * K)) + n + N + K + 1))
  have t2 := (time_mask (r1 a0 a1 a2 (xs.flatMap (Component.bitsBE K))) K N M (xs.take (n * N)) X1
    (by simp [r1, r0, hl0, n]) (by simp [r1, N]) (fun v hv' => hv v (List.mem_of_mem_take hv'))
    (by simp [r1, r0, hsplitX]) (by simp [r1, K])
    (by simp [r1, r0]) (by simp [r1, r0]) (by simp [r1, r0]) (by simp [r1, r0]) (by simp [r1, r0])
    hK hN (by simp [r1, r0, n]; exact hn) (by
      simp only [tot, r1, r0, rep, List.length_replicate, List.length_nil, hX]
      linarith only [qn, qN, qK, qnNK, q1, hMdef])).trans
    (le_of_eq (by simp [r1, n]) : _ ≤ 30 * n * N * K * (M + 3))
  have t3 := time_mvYT { r0 a0 a1 a2 X1 with un := rep n, uN := rep N, uK := rep K, Y := Y0 } M
    rfl (by
      simp only [tot, r0, rep, List.length_replicate, List.length_nil, hX1, hY0]
      linarith only [qn, qN, qK, qnNK, q1, hMdef])
  have t4 := (time_mask { r0 a0 a1 a2 X1 with un := rep n, uN := rep N, uK := rep K, T := Y0 }
    K N M (xs.drop (n * N)) [] (by simp [r0, hl1]) rfl
    (fun v hv' => hv v (List.mem_of_mem_drop hv')) (by simp [r0, X1]) rfl rfl rfl rfl rfl rfl
    hK hN (by simp only [r0, rep, List.length_replicate]; exact hn) (by
      simp only [tot, r0, rep, List.length_replicate, List.length_nil, hX1, hY0]
      linarith only [qn, qN, qK, qnNK, q1, hMdef])).trans
    (le_of_eq (by simp [r0]) : _ ≤ 30 * n * N * K * (M + 3))
  have t5 := time_swapYT { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                               Y := Y1, T := Y0 } M (by
      simp only [tot, r0, rep, List.length_replicate, List.length_nil, hY1, hY0]
      linarith only [qn, qN, qK, qnNK, q1, hMdef])
  have t6 := (time_outT { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                               Y := Y0, T := Y1 } K N M rfl rfl hK hN
    (by simp only [r0, rep, List.length_replicate]; exact hn) rfl rfl rfl rfl rfl rfl (by
      simp only [tot, r0, rep, List.length_replicate, List.length_nil, hY0, hY1]
      linarith only [qn, qN, qK, qnNK, q1, qKNK, qNK, hQ, hMdef])).trans
    (le_of_eq (by simp [r0]) : _ ≤ 170 * n * N * (K * K) * (M + 3))
  have t7 := (time_idle { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                               O := colPlanes n N K Y0 Y1 } M rfl (by
      simp only [tot, r0, rep, List.length_replicate, List.length_nil, hO]
      linarith only [qn, qN, qK, q1, hMdef])).trans
    (le_of_eq (by simp only [hO]) : _ ≤ 2 * M + 5 + (2 + 2 * Q * (4 * M + 9)))
  have t8 := time_finB { r0 a0 a1 a2 [] with un := rep n, uN := rep N, uK := rep K,
                                              O := colPlanes n N K Y0 Y1 } M (by
      simp only [tot, r0, rep, List.length_replicate, List.length_nil, hO]
      linarith only [qn, qN, qK, q1, hMdef])
  have hB : a0.length + a1.length + a2.length + 2 * (n * (N * K)) + n + N + K + 1 ≤ M + 3 := by
    linarith only [qn, qN, qK, qnNK, hMdef]
  have hA3 : a0.length + a1.length + a2.length + n + N + K + 3 ≤ M + 3 := by
    linarith only [qn, qN, qK, q1, hMdef]
  have u1 := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hA3) hB
  have hnNK : n * N * K ≤ M + 3 := by
    have : n * N * K = n * (N * K) := Nat.mul_assoc _ _ _
    linarith only [this, qnNK, hMdef]
  have u2 := Nat.mul_le_mul_right (M + 3) (Nat.mul_le_mul_left 60 hnNK)
  have hQ' : n * N * (K * K) ≤ M + 3 := by
    have : n * N * (K * K) = Q := by rw [hQ]; ring
    linarith only [this, hMdef]
  have u3 := Nat.mul_le_mul_right (M + 3) (Nat.mul_le_mul_left 170 hQ')
  have u4 := Nat.mul_le_mul (show 2 * Q ≤ M + 3 by linarith only [hMdef])
    (show 4 * M + 9 ≤ 4 * (M + 3) by omega)
  linarith [u1, u2, u3, u4, t1, t2, t3, t4, t5, t6, t7, t8, Nat.zero_le (M * M)]

end GInvTTM

end SigabaNeo.Circuit.RingOps
