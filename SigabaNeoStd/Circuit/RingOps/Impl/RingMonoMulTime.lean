import SigabaNeoStd.Circuit.RingOps.Impl.RingMonoMulRun
import SigabaNeoStd.Machines.ComponentMachine.Words.F1

/-!
# The time of the `MonoMul` program

With `Mu` the sum of the lengths of the words a phase may hold, the setup takes `O(Mu²)` steps
and the rounds take `N` times `Rr`, the charged time of a round:
`Θ((|m| + E + K + 1) M)` for words of length `M` (`cnt_rbody`). The rounds keep every word below
`2 Mu + 10`, and they leave the words `m`, `x`, `1^K`, `1^{N K}` and `1^N` alone, which bounds
their time from below.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.BranchGate
open SigabaNeo.ComponentMachines.Monomial SigabaNeo.ComponentMachines.Words Cslib Turing

namespace MonoMulTM

theorem cnt_seq (M : ℕ) (p q : Prog 28) (s : Tape.Store 28) :
    cnt M (.seq p q) s = cnt M p s + cnt M q (run p s) := rfl

theorem cnt_prim (M : ℕ) (p : Prim 28) (s : Tape.Store 28) :
    cnt M (.prim p) s = 2 * (M + p.pad) + 3 := rfl

/-! ### One round -/

/-- The charged time of a round, for the words `m` (`sa` bits) and `x` (`sx` bits). -/
def Rr (M sa sx K : ℕ) : ℕ :=
  19 * (2 * M + 3) + 2 + sa * (28 * M + 46) + (if sa = 0 then 1 else 0) + sx * (28 * M + 46) +
    (if sx = 0 then 1 else 0) + (1 + if K - 1 = 0 then 1 else (K - 1) * (4 * M + 9)) +
    (1 + if K = 0 then 2 * M + 3 else 2 * M + 5)

theorem cnt_mulP (M : ℕ) (B : Bs) (s : Tape.Store 28) (h3 : s 3 = B.a3) (h4 : s 4 = B.a4) :
    cnt M mulP s = 8 * (2 * M + 3) + 2 + B.a3.length * (28 * M + 46) +
      (if B.a3 = [] then 1 else 0) + B.a4.length * (28 * M + 46) +
      (if B.a4 = [] then 1 else 0) := by
  simp only [mulP, seqs, cnt_seq, cnt_prim, Prim.pad]
  rw [cnt_mulModX M (r := 16) (b := 18) (by decide), cnt_mulModX M (r := 17) (b := 19) (by decide)]
  have e1 : (run (.prim (.copy 18 3)) s) 18 = B.a3 := by simp [run_prim, Prim.apply, h3]
  have e2 : (run (.prim (.copy 19 4)) (run (mulModX 16 12 18 11 20 21)
      (run (.prim (.copy 18 3)) s))) 19 = B.a4 := by
    simp only [run_prim, Prim.apply, Function.update_self]
    rw [run_eq_of_preserves (mulModX 16 12 18 11 20 21) rfl
      (preserves_mulModX (by decide) (by decide) (by decide) (by decide))]
    simp [h4]
  rw [e1, e2]
  ring

theorem cnt_wr (M K : ℕ) (s : Tape.Store 28) (h9 : s 9 = ones K) :
    cnt M wr s = 3 * (2 * M + 3) + (1 + if K - 1 = 0 then 1 else (K - 1) * (4 * M + 9)) +
      (1 + if K = 0 then 2 * M + 3 else 2 * M + 5) := by
  set s3 := run (.prim (.tail 24)) (run (.prim (.copy 24 9))
    (run (.prim (.carry Words.andOp 22 13)) s)) with hs3
  have e24 : s3 24 = ones (K - 1) := by
    simp [hs3, run_prim, Prim.apply, h9, List.tail_replicate]
  have e9 : run (.loop 24 (.prim (.snocHead 25 23))) s3 9 = ones K := by
    rw [run_eq_of_preserves (.loop 24 (.prim (.snocHead 25 23))) rfl
      (preserves_of_preservesB (by decide))]
    simp [hs3, run_prim, Prim.apply, h9]
  have e : cnt M wr s = 3 * (2 * M + 3) + cnt M (.loop 24 (.prim (.snocHead 25 23))) s3 +
      cnt M (.ifBlank 9 (.prim (.clear 24)) (.prim (.snocHead 25 22)))
        (run (.loop 24 (.prim (.snocHead 25 23))) s3) := by
    simp only [wr, seqs, cnt_seq, cnt_prim, Prim.pad, hs3]; ring
  rw [e, cnt_loop_prim, e24]
  simp only [cnt, e9, Prim.pad, List.replicate_eq_nil_iff, List.length_replicate,
    show 2 * M + 4 + (2 * (M + 1) + 3) = 4 * M + 9 by ring]
  clear e
  split_ifs <;> omega

theorem cnt_cmpP (M : ℕ) (s : Tape.Store 28) : cnt M cmpP s = 2 * (2 * M + 3) := by
  simp only [cmpP, cnt_seq, cnt_prim, Prim.pad]; ring

theorem cnt_incP (M : ℕ) (s : Tape.Store 28) : cnt M incP s = 6 * (2 * M + 3) := by
  simp only [incP, seqs, cnt_seq, cnt_prim, Prim.pad]; ring

/-- **The charged time of a round.** -/
theorem cnt_rbody (M : ℕ) (B : Bs) (hN : 1 ≤ B.N) (j : ℕ) (hj : j < B.N) (w : List Bool) :
    cnt M rbody (Function.update (G B j) 26 w) = Rr M B.a3.length B.a4.length B.K := by
  rw [rbody, cnt_seq, cnt_mulP M B _ (by simp [G]) (by simp [G]),
    run_mulP B hN _ (by simp [G]) (by simp [G]) (by simp [G]) (by simp [G])
      (by simp [G]) (by simp [G]) (by simp [G]) (by simp [G]) (by simp [G]) (by simp [G]),
    cnt_seq, cnt_cmpP, cnt_seq, cnt_wr M B.K _ (by simp [cmpP, run_seq, run_prim, Prim.apply, G]), cnt_incP]
  simp only [Rr, List.length_eq_zero_iff]
  ring

/-! ### The rounds -/

/-- A bound on every word of the setup and the round stores. -/
def Mu (B : Bs) : ℕ := B.a0.length + B.a1.length + B.a2.length + B.a3.length + B.a4.length +
  B.N + B.K + B.N * B.K + 4

theorem length_Y (B : Bs) (j : ℕ) : (Y B j).length = j * B.K := by
  induction j with
  | zero => simp [Y]
  | succ j ih =>
    rw [Y, List.range_succ, List.flatMap_append, List.length_append, ← Y, ih]
    simp [Nat.succ_mul]

theorem maxLen_G (B : Bs) (j : ℕ) (hj : j ≤ B.N) : maxLen (G B j) ≤ Mu B := by
  have hY : (Y B j).length ≤ B.N * B.K := by rw [length_Y]; exact Nat.mul_le_mul_right _ hj
  refine maxLen_ofList_le fun x hx => ?_
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Mu, List.length_replicate, Component.length_bitsBE, List.length_cons,
    List.length_nil, Bs.W] <;> omega

theorem lenBound_rbody (L : ℕ) : lenBound rbody L ≤ 2 * L + 10 := by
  have h1 : ∀ L, lenBound mulP L = L := lenBound_eq mulP rfl
  have h2 : ∀ L, lenBound incP L = L := lenBound_eq incP rfl
  simp only [rbody, lenBound, h1, h2, cmpP, wr, seqs, Prim.grow]
  have h3 : ∀ x, iterMax (fun L => L + 1) x = 2 * x := iterMax_add_one
  simp only [h3]
  omega

theorem maxLe_rounds (B : Bs) (hN : 1 ≤ B.N) : MaxLe (2 * Mu B + 10) rounds (G B 0) := by
  have e : G B 0 = Function.update (G B 0) 26 (ones B.N) := by
    funext i; simp only [Function.update_apply]; fin_cases i <;> simp [G]
  rw [e]
  intro j hj
  rw [Function.update_self, List.length_replicate] at hj
  have hstep : ∀ j < (ones B.N).length, ∀ w, run rbody (Function.update (G B j) 26 w) =
      Function.update (G B (j + 1)) 26 w := fun j hj w => rstep B hN j (by simpa using hj) w
  rw [Sampler.iter_stage 26 rbody (G B) (ones B.N) hstep j (by simp; omega), Sampler.tailAt_update']
  have hM : ∀ v : List Bool, v.length ≤ B.N → maxLen (Function.update (G B j) 26 v) ≤ Mu B :=
    fun v hv => maxLen_update_le _ _ _ (maxLen_G B j hj.le) (by simp only [Mu]; omega)
  refine ⟨(hM _ (by simp)).trans (by omega), ?_⟩
  refine maxLe_mono ((lenBound_rbody _).trans (by omega))
    (maxLe_lenBound rbody rfl _ _ (hM _ (by simp; omega)))

theorem cnt_rounds (B : Bs) (hN : 1 ≤ B.N) (M : ℕ) :
    cnt M rounds (G B 0) = 1 + B.N * (2 * M + 4 + Rr M B.a3.length B.a4.length B.K) := by
  have e : G B 0 = Function.update (G B 0) 26 (ones B.N) := by
    funext i; simp only [Function.update_apply]; fin_cases i <;> simp [G]
  rw [e, rounds, Sampler.cnt_stage M 26 rbody (G B) (ones B.N) _
    (fun j hj w => rstep B hN j (by simpa using hj) w)
    (fun j hj w => cnt_rbody M B hN j (by simpa using hj) w)]
  simp only [List.replicate_eq_nil_iff, List.length_replicate]
  rw [if_neg (by omega)]

theorem time_rounds_le (B : Bs) (hN : 1 ≤ B.N) : exactTime rounds (G B 0) ≤
    1 + B.N * (2 * (2 * Mu B + 10) + 4 + Rr (2 * Mu B + 10) B.a3.length B.a4.length B.K) := by
  rw [← cnt_rounds B hN]
  exact exactTime_le_cnt _ _ (maxLe_rounds B hN)

theorem time_rounds_ge (B : Bs) (hN : 1 ≤ B.N) (c : Fin 28) (hc : rounds.Preserves c) :
    B.N * Rr (G B 0 c).length B.a3.length B.a4.length B.K ≤ exactTime rounds (G B 0) := by
  have h := cnt_le_exactTime _ _ (maxGe_of_preserves rounds rfl hc (G B 0))
  rw [cnt_rounds B hN] at h
  have := Nat.mul_le_mul_left B.N (Nat.le_add_left (Rr (G B 0 c).length B.a3.length B.a4.length
    B.K) (2 * (G B 0 c).length + 4))
  omega

/-! ### The setup -/

theorem rep_bound (n N M : ℕ) (hn : n ≤ M) (hnN : n * N ≤ M) :
    (1 + if ones n = [] then 1 else (ones n).length * (2 * M + 4 + (2 * M + 3 +
      (1 + if ones N = [] then 1 else (ones N).length * (4 * M + 9))))) ≤
      20 * ((M + 1) * (M + 1)) := by
  simp only [List.replicate_eq_nil_iff, List.length_replicate]
  split_ifs
  all_goals try nlinarith
  all_goals
    have e : n * (2 * M + 4 + (2 * M + 3 + (1 + N * (4 * M + 9)))) =
        n * (4 * M + 8) + (n * N) * (4 * M + 9) := by ring
    rw [e]
    have := Nat.mul_le_mul_right (4 * M + 8) hn
    have := Nat.mul_le_mul_right (4 * M + 9) hnN
    nlinarith

theorem unary_bound {a v M : ℕ} (ha : a ≤ M) (hv : v ≤ M) :
    20 * (a + v + 1) * (M + 1) ≤ 20 * (2 * M + 1) * (M + 1) :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

theorem time_units (B : Bs) : exactTime units (S0 B) ≤ 150 * (Mu B + 1) * (Mu B + 1) := by
  set M := Mu B with hM
  have hb : B.a0.length + B.a1.length + B.a2.length + B.a3.length + B.a4.length +
      B.N + B.K + B.N * B.K + 4 = M := rfl
  have m0 : maxLen (S0 B) ≤ M := maxLen_ofList_le (by
    intro x hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega)
  set U1 := Function.update (S0 B) 8 (ones B.N)
  set U2 := Function.update U1 9 (ones B.K)
  set U3 := Function.update U2 26 (ones B.N)
  set U4 := Function.update U3 27 (ones B.N)
  have m1 : maxLen U1 ≤ M := maxLen_update_le _ _ _ m0 (by simp; omega)
  have m2 : maxLen U2 ≤ M := maxLen_update_le _ _ _ m1 (by simp; omega)
  have m3 : maxLen U3 ≤ M := maxLen_update_le _ _ _ m2 (by simp; omega)
  have m4 : maxLen U4 ≤ M := maxLen_update_le _ _ _ m3 (by simp; omega)
  have r1 : run (unaryB 0 5 6 8 7) (S0 B) = U1 :=
    run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ rfl rfl rfl rfl
  have r2 : run (unaryB 1 5 6 9 7) U1 = U2 :=
    run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ rfl rfl rfl rfl
  have r3 : run (.prim (.copy 26 8)) U2 = U3 := by
    simp only [run_prim, Prim.apply]; rw [show U2 8 = ones B.N by simp [U2, U1]]
  have r4 : run (.prim (.copy 27 8)) U3 = U4 := by
    simp only [run_prim, Prim.apply]; rw [show U3 8 = ones B.N by simp [U3, U2, U1]]
  have t1 := (exactTime_unaryB_le (src := 0) (rem := 5) (cnt' := 6) (dst := 8) (tmp := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (S0 B) rfl rfl rfl rfl m0 (show B.N ≤ M by omega)).trans
    (unary_bound (by simp; omega) (show B.N ≤ M by omega))
  have t2 := (exactTime_unaryB_le (src := 1) (rem := 5) (cnt' := 6) (dst := 9) (tmp := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) U1 rfl rfl rfl rfl m1 (show B.K ≤ M by omega)).trans
    (unary_bound (by simp [U1]; omega) (show B.K ≤ M by omega))
  have t3 : exactTime (.prim (.copy 26 8)) U2 ≤ 2 * M + 3 := by
    simp only [exactTime_prim, Prim.pad]; omega
  have t4 : exactTime (.prim (.copy 27 8)) U3 ≤ 2 * M + 3 := by
    simp only [exactTime_prim, Prim.pad]; omega
  have h8 : U4 8 = ones B.N := by simp [U4, U3, U2, U1]
  have h9 : U4 9 = ones B.K := by simp [U4, U3, U2, U1]
  have h10 : U4 10 = [] := by simp [U4, U3, U2, U1]
  have h6 : U4 6 = [] := by simp [U4, U3, U2, U1]
  have t5 : exactTime (RingArithmetic.rep 8 9 6 10 true) U4 ≤
      cnt M (RingArithmetic.rep 8 9 6 10 true) U4 :=
    exactTime_le_cnt _ _ (RingArithmetic.maxLe_rep (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) true U4 h6 m4 (by rw [h8, h9, h10]; simp; omega))
  rw [RingArithmetic.cnt_rep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    true M U4 h6, h8, h9] at t5
  have t5' := le_trans t5 (rep_bound B.N B.K M (by omega) (by omega))
  have hX : 20 * (2 * M + 1) * (M + 1) ≤ 40 * ((M + 1) * (M + 1)) := by nlinarith
  have hY : 2 * M + 3 ≤ 3 * ((M + 1) * (M + 1)) := by nlinarith
  have hZ : 150 * (M + 1) * (M + 1) = 150 * ((M + 1) * (M + 1)) := by ring
  rw [units, exactTime_seq, r1, exactTime_seq, r2, exactTime_seq, r3, exactTime_seq, r4, hZ]
  clear_value U1 U2 U3 U4
  generalize (M + 1) * (M + 1) = Q at hX hY t5'
  generalize 20 * (2 * M + 1) * (M + 1) = X at hX t1 t2
  omega

theorem maxLen_SU (B : Bs) : maxLen (SU B) ≤ Mu B := by
  refine maxLen_ofList_le fun x hx => ?_
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Mu, List.length_replicate, List.length_nil] <;> omega

theorem time_setup (B : Bs) : exactTime setup (S0 B) ≤ 300 * (Mu B + 1) * (Mu B + 1) := by
  have e : exactTime setup (S0 B) = exactTime units (S0 B) + exactTime regs (SU B) := by
    rw [← run_units]; rfl
  have h1 := time_units B
  have h2 := exactTime_le_timeBound regs rfl _ _ (maxLen_SU B)
  have h3 : timeBound regs (Mu B) ≤ 150 * (Mu B + 1) := by
    simp only [regs, rQ, rG, rC, seqs, timeBound, lenBound, Prim.pad, Prim.grow]; omega
  rw [e]
  have : 150 * (Mu B + 1) * (Mu B + 1) + 150 * (Mu B + 1) ≤ 300 * (Mu B + 1) * (Mu B + 1) := by
    nlinarith
  omega

/-! ### The whole program -/

theorem exactTime_prog (B : Bs) (hN : 1 ≤ B.N) : exactTime prog (S0 B) =
    exactTime setup (S0 B) + exactTime rounds (G B 0) +
      exactTime fin (Function.update (G B B.N) 26 []) := by
  rw [← run_rounds B hN, ← run_setup]; rfl

theorem time_fin (B : Bs) :
    exactTime fin (Function.update (G B B.N) 26 []) ≤ 28 * (2 * (Mu B + 28) + 3) := by
  have hs : maxLen (Function.update (G B B.N) 26 []) ≤ Mu B :=
    maxLen_update_le _ _ _ (maxLen_G B B.N le_rfl) (by simp)
  have h := exactTime_line_le (.copy 0 25) [.clear 1, .clear 2, .clear 3, .clear 4, .clear 5,
    .clear 6, .clear 7, .clear 8, .clear 9, .clear 10, .clear 11, .clear 12, .clear 13, .clear 14,
    .clear 15, .clear 16, .clear 17, .clear 18, .clear 19, .clear 20, .clear 21, .clear 22,
    .clear 23, .clear 24, .clear 25, .clear 26, .clear 27] _ hs
  simp only [List.length_cons, List.length_nil] at h
  rw [fin]; omega

theorem time_prog_le (B : Bs) (hN : 1 ≤ B.N) : exactTime prog (S0 B) ≤
    300 * (Mu B + 1) * (Mu B + 1) +
      (1 + B.N * (2 * (2 * Mu B + 10) + 4 + Rr (2 * Mu B + 10) B.a3.length B.a4.length B.K)) +
      28 * (2 * (Mu B + 28) + 3) := by
  rw [exactTime_prog B hN]
  have := time_setup B
  have := time_rounds_le B hN
  have := time_fin B
  omega

theorem time_prog_ge (B : Bs) (hN : 1 ≤ B.N) (c : Fin 28) (hc : rounds.Preserves c) :
    B.N * Rr (G B 0 c).length B.a3.length B.a4.length B.K ≤ exactTime prog (S0 B) := by
  rw [exactTime_prog B hN]
  have := time_rounds_ge B hN c hc
  omega

end MonoMulTM

end SigabaNeo.Circuit.RingOps
