import SigabaNeoStd.Circuit.RingOps.Impl.RingGDecRun

/-!
# The bit-plane program of `GInvT`

The tapes of `SigabaNeoStd.Circuit.RingOps.Impl.RingGDecRun`, with `21` holding the masked words `T` of the second
row and `22` a swap buffer `U`. `mask` runs twice: the first row of `n` ring elements is masked into
`Y` and moved to `T`, the second row is masked into `Y`, and the two are swapped. For every column
`c < n` the program then writes the `K` bit planes of element `c` of the first row (`elem`, from
`Y`), drops it, swaps `Y` and `T`, does the same for the second row, and swaps back.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.BranchGate Cslib Turing

namespace GInvTTM

open RotBlocksTM (rep)
open GDecTM

/-! ### The program -/

/-- Swap `Y` and `T` through `U`. -/
def swapYT : Prog 23 :=
  .seq (.prim (.copy 22 18)) (.seq (.prim (.copy 18 21)) (.seq (.prim (.copy 21 22))
    (.prim (.clear 22))))

/-- Move `Y` to `T`. -/
def mvYT : Prog 23 := .seq (.prim (.copy 21 18)) (.prim (.clear 18))

/-- One column: the planes of the first element of `Y`, then of the first element of `T`. -/
def cBody : Prog 23 := .seq eBody (.seq swapYT (.seq eBody swapYT))

/-- The `n` columns. -/
def outT : Prog 23 := .seq (.prim (.copy 10 4)) (.loop 10 cBody)

def partA : Prog 23 :=
  .seq unary3 (.seq mask (.seq mvYT (.seq mask (.seq swapYT (.seq outT idle)))))

def prog : Prog 23 := .seq partA finB

theorem wf : prog.WF := by
  simp [prog, partA, finB, line, unary3, unaryB, unaryBody, mask, maskRow, maskBody, GDecTM.mvK,
    outT, cBody, swapYT, mvYT, eBody, GDecTM.elem, GDecTM.iBody, GDecTM.jBody, dropRow, idle, skip,
    Prog.WF, Prog.Preserves, Prim.writes]

theorem coinFree : prog.CoinFree := rfl

/-- The tapes whose words are the same for all inputs of the same parameters. -/
def P : Finset (Fin 23) := Finset.univ \ {3, 10, 15, 16, 17, 18, 19, 21, 22}

theorem obp_maskBody : ObP P maskBody := by
  unfold maskBody GDecTM.mvK
  refine .seq (.seq (ObP.prim' (by decide)) (.loop _ (.seq (ObP.prim' (by decide))
    (ObP.prim' (by decide))))) (.seq (ObP.prim' (by decide)) (.seq (.ifBitX 17
      (ObP.prim' (by decide)) (ObP.prim' (by decide))
      (crossOK_of_obl (.prim _) (.prim _) rfl rfl rfl
        (by intro t ht; simp only [P, Finset.mem_sdiff] at ht; simp [Prog.Preserves, Prim.writes]
            ; intro h; subst h; simp at ht)
        (by intro t ht; simp only [P, Finset.mem_sdiff] at ht; simp [Prog.Preserves, Prim.writes]
            ; intro h; subst h; simp at ht)))
      (.seq (.seq (ObP.prim' (by decide)) (.loop _ (.seq (ObP.prim' (by decide))
        (ObP.prim' (by decide))))) (ObP.prim' (by decide)))))

theorem obp_mask : ObP P mask :=
  .seq (ObP.prim' (by decide)) (.loop _ (.seq (ObP.prim' (by decide)) (.loop _ obp_maskBody)))

theorem obp_partA : ObP P partA := by
  refine .seq ?_ (.seq obp_mask (.seq ?_ (.seq obp_mask ?_)))
  · unfold unary3 unaryB unaryBody
    obp_tac
  · unfold mvYT
    obp_tac
  · unfold swapYT outT cBody eBody GDecTM.elem GDecTM.iBody GDecTM.jBody dropRow idle skip
    obp_tac

theorem obp_finB : ObP ∅ finB := obp_line _ _

/-! ### Runs -/

theorem run_swapYT (r : Rc) : run swapYT (st r) = st { r with Y := r.T, T := r.Y, U := [] } := by
  simp only [swapYT, run_seq, run_prim, Prim.apply, st_18, upd_22, st_21, upd_18, st_22, upd_21]

theorem run_mvYT (r : Rc) : run mvYT (st r) = st { r with Y := [], T := r.Y } := by
  simp only [mvYT, run_seq, run_prim, Prim.apply, st_18, upd_21, upd_18]

theorem run_eBody (r : Rc) (K N : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hS : r.S = [])
    (hcD : r.cD = []) (hcC : r.cC = []) :
    run eBody (st r) = st { r with Y := r.Y.drop (N * K), O := r.O ++ planes K N r.Y, cB := [],
                                   D := [] } := by
  rw [eBody, run_seq, run_elem _ K N huK huN hS hcD hcC, run_dropRow _ K (by simpa using huK)
    (by simpa using hcD)]
  simp [huN, hcC]

/-- The planes of the first `c` columns. -/
def colPlanes (c N K : ℕ) (Y T : List Bool) : List Bool :=
  (List.range c).flatMap fun e =>
    planes K N (Y.drop (e * (N * K))) ++ planes K N (T.drop (e * (N * K)))

theorem run_cBody (r : Rc) (K N : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hS : r.S = [])
    (hcD : r.cD = []) (hcC : r.cC = []) :
    run cBody (st r) = st { r with Y := r.Y.drop (N * K), T := r.T.drop (N * K),
                                   O := r.O ++ planes K N r.Y ++ planes K N r.T, cB := [], D := [],
                                   U := [] } := by
  rw [cBody, run_seq, run_eBody _ K N huK huN hS hcD hcC, run_seq, run_swapYT, run_seq,
    run_eBody _ K N (by simpa using huK) (by simpa using huN) (by simpa using hS)
      (by simpa using hcD) (by simpa using hcC), run_swapYT]

theorem run_outT (r : Rc) (K N : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hS : r.S = [])
    (hcD : r.cD = []) (hcC : r.cC = []) (hcB : r.cB = []) (hD : r.D = []) (hU : r.U = []) :
    run outT (st r) = st { r with Y := r.Y.drop (r.un.length * (N * K)),
                                  T := r.T.drop (r.un.length * (N * K)),
                                  O := r.O ++ colPlanes r.un.length N K r.Y r.T, cA := [] } := by
  let G : ℕ → Tape.Store 23 := fun e =>
    st { r with Y := r.Y.drop (e * (N * K)), T := r.T.drop (e * (N * K)),
                O := r.O ++ colPlanes e N K r.Y r.T, cA := [] }
  have e0 : st { r with cA := r.un } = Function.update (G 0) 10 r.un := by
    simp only [G, upd_10, Nat.zero_mul, List.drop_zero, colPlanes, List.range_zero,
      List.flatMap_nil, List.append_nil]
  rw [outT, run_seq, run_prim, Prim.apply, st_4, upd_10, e0, run_loopG 10 cBody G r.un]
  · simp only [G, upd_10]
  · intro e _ w
    simp only [G, upd_10]
    rw [run_cBody _ K N (by simpa using huK) (by simpa using huN) (by simpa using hS)
      (by simpa using hcD) (by simpa using hcC)]
    simp only [List.drop_drop, colPlanes, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc, hcB, hD, hU, Nat.succ_mul,
      Nat.add_comm (N * K) (e * (N * K))]

theorem run_prog (a0 a1 a2 : List Bool) (xs : List ℕ)
    (hxs : xs.length = 2 * (bitsVal a0 * bitsVal a1)) (hv : ∀ v ∈ xs, v < 2 ^ bitsVal a2) :
    run prog (st (r0 a0 a1 a2 (xs.flatMap (Component.bitsBE (bitsVal a2))))) =
      ofList [colPlanes (bitsVal a0) (bitsVal a1) (bitsVal a2)
        ((xs.take (bitsVal a0 * bitsVal a1)).flatMap (mkw (bitsVal a2)))
        ((xs.drop (bitsVal a0 * bitsVal a1)).flatMap (mkw (bitsVal a2)))] := by
  have hX : xs.flatMap (Component.bitsBE (bitsVal a2)) =
      (xs.take (bitsVal a0 * bitsVal a1)).flatMap (Component.bitsBE (bitsVal a2)) ++
        (xs.drop (bitsVal a0 * bitsVal a1)).flatMap (Component.bitsBE (bitsVal a2)) := by
    rw [← List.flatMap_append, List.take_append_drop]
  have hl0 : (xs.take (bitsVal a0 * bitsVal a1)).length = bitsVal a0 * bitsVal a1 := by
    rw [List.length_take, hxs]; omega
  have hl1 : (xs.drop (bitsVal a0 * bitsVal a1)).length = bitsVal a0 * bitsVal a1 := by
    rw [List.length_drop, hxs]; omega
  have hY0 : ((xs.take (bitsVal a0 * bitsVal a1)).flatMap (mkw (bitsVal a2))).length =
      bitsVal a0 * (bitsVal a1 * bitsVal a2) := by
    rw [List.length_flatMap]
    simp only [length_mkw, List.map_const', List.sum_replicate, smul_eq_mul, hl0, Nat.mul_assoc]
  have hY1 : ((xs.drop (bitsVal a0 * bitsVal a1)).flatMap (mkw (bitsVal a2))).length =
      bitsVal a0 * (bitsVal a1 * bitsVal a2) := by
    rw [List.length_flatMap]
    simp only [length_mkw, List.map_const', List.sum_replicate, smul_eq_mul, hl1, Nat.mul_assoc]
  rw [prog, run_seq, partA, run_seq, run_unary3, run_seq,
    run_mask _ (bitsVal a2) (bitsVal a1) (xs.take (bitsVal a0 * bitsVal a1))
      ((xs.drop (bitsVal a0 * bitsVal a1)).flatMap (Component.bitsBE (bitsVal a2))) ?_ ?_
      (fun v hv' => hv v (List.mem_of_mem_take hv')) ?_ ?_ ?_ ?_ ?_ ?_,
    run_seq, run_mvYT, run_seq,
    run_mask _ (bitsVal a2) (bitsVal a1) (xs.drop (bitsVal a0 * bitsVal a1)) [] ?_ ?_
      (fun v hv' => hv v (List.mem_of_mem_drop hv')) ?_ ?_ ?_ ?_ ?_ ?_,
    run_seq, run_swapYT, run_seq,
    run_outT _ (bitsVal a2) (bitsVal a1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, run_idle _ ?_, run_finB]
  all_goals simp [r1, r0, hxs, hX, hl0, hl1, hY0, hY1]

/-! ### Reading the bits -/

theorem planes_eq (N K : ℕ) (xs : List ℕ) (e : ℕ) (hc : ∀ j < N, e * N + j < xs.length) :
    planes K N ((xs.flatMap (mkw K)).drop (e * (N * K))) =
      (List.range K).flatMap fun i => (List.range N).flatMap fun j =>
        List.replicate (K - 1) false ++ [((xs.getD (e * N + j) 0) % (2 ^ K - 1)).testBit i] := by
  unfold planes plane
  refine List.flatMap_congr fun i hi => List.flatMap_congr fun j hj => ?_
  rw [List.mem_range] at hi hj
  rw [List.drop_drop, List.drop_drop,
    show e * (N * K) + (K - 1 - i + j * K) = (e * N + j) * K + (K - 1 - i) by
      rw [Nat.add_mul, Nat.mul_assoc]; omega,
    read_bit K xs _ i (hc j hj) hi, List.getD_eq_getElem _ _ (hc j hj)]

/-- The bit words of the digits of the transpose: for `c < n`, `r < 2`, `i < K`, `j < N`, the
word `0^{K−1} b` with `b` bit `i` of coefficient `(r n + c) N + j` modulo `2^K − 1`. -/
def digitsT (n N K : ℕ) (xs : List ℕ) : List Bool :=
  (List.range n).flatMap fun c => (List.range 2).flatMap fun r => (List.range K).flatMap fun i =>
    (List.range N).flatMap fun j =>
      List.replicate (K - 1) false ++ [((xs.getD ((r * n + c) * N + j) 0) % (2 ^ K - 1)).testBit i]

theorem colPlanes_eq (n N K : ℕ) (xs : List ℕ) (hxs : xs.length = 2 * (n * N)) :
    colPlanes n N K ((xs.take (n * N)).flatMap (mkw K)) ((xs.drop (n * N)).flatMap (mkw K)) =
      digitsT n N K xs := by
  unfold colPlanes digitsT
  refine List.flatMap_congr fun c hc => ?_
  rw [List.mem_range] at hc
  have hb : ∀ j < N, c * N + j < n * N := fun j hj => by
    have := Nat.mul_le_mul_right N (show c + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this
    omega
  rw [planes_eq N K _ c (fun j hj => by rw [List.length_take]; have := hb j hj; omega),
    planes_eq N K _ c (fun j hj => by rw [List.length_drop]; have := hb j hj; omega)]
  simp only [show List.range 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  congr 1
  · refine List.flatMap_congr fun i _ => List.flatMap_congr fun j hj => ?_
    rw [List.mem_range] at hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (hb j hj), ← List.getD_eq_getElem?_getD]
  · refine List.flatMap_congr fun i _ => List.flatMap_congr fun j hj => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      show n * N + (c * N + j) = (n + c) * N + j by rw [Nat.add_mul, Nat.add_assoc]]

end GInvTTM

end SigabaNeo.Circuit.RingOps
