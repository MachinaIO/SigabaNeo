import PE.ExpLUT.Impl.RingInBoxRun
import PE.ExpLUT.Impl.Words.F1

/-!
# The time of the `InBox` program

With `Mu` the sum of the lengths of the words a phase may hold, the setup `partA` takes
`O(Mu²)` steps and the rounds `partB` take `n N` times `Rb`, the charged time of a round:
`Θ((K + B + C + 1) M)` for words of length `M` (`cnt_cbody`). The words of `partB` never grow, and
it leaves the input word and the unary words `1^B`, `1^C`, `1^{n N}` alone, which bounds its time
from below.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.ExpLUTRing
open SigabaNeo.ComponentMachines.ExpLUTBox SigabaNeo.ComponentMachines.ExpLUTWords Cslib Turing

namespace InBoxTM

theorem cnt_seq (M : ℕ) (p q : Prog 22) (s : Tape.Store 22) :
    cnt M (.seq p q) s = cnt M p s + cnt M q (run p s) := rfl

theorem cnt_prim (M : ℕ) (p : Prim 22) (s : Tape.Store 22) :
    cnt M (.prim p) s = 2 * (M + p.pad) + 3 := rfl

/-- A loop of one primitive without padding, over a counter of `L` cells. -/
def loopC (M L : ℕ) : ℕ := 1 + if L = 0 then 1 else L * (4 * M + 7)

/-- The charged time of a round. -/
def Rb (M K B C : ℕ) : ℕ := 10 * (2 * M + 3) + 1 + loopC M K + loopC M B + loopC M C

theorem loopC_eq (M L : ℕ) : 1 + (if ones L = [] then 1 else (ones L).length *
    (2 * M + 4 + (2 * (M + 0) + 3))) = loopC M L := by
  simp only [loopC, List.replicate_eq_nil_iff, List.length_replicate]
  split_ifs <;> ring

theorem cnt_cmpP (M : ℕ) (s : Tape.Store 22) : cnt M cmpP s = 1 + 4 * (2 * M + 3) := by
  simp only [cmpP, condCarry, cnt_seq, cnt_prim,
    cnt_ifBit_prims M 20 (.carry notOp 20 20) (.carry keepOp 20 20) rfl, Prim.pad]
  ring

theorem cnt_idleP (M : ℕ) (s : Tape.Store 22) (B C : ℕ) (h10 : s 10 = ones B)
    (h11 : s 11 = ones C) : cnt M idleP s = 4 * (2 * M + 3) + loopC M B + loopC M C := by
  simp only [idleP, cnt_seq, cnt_prim, cnt_loop_prim, run_seq, run_prim, Prim.pad]
  rw [run_loop_clear 16 15 (by decide)]
  simp only [Prim.apply, Function.update_apply]
  simp only [Fin.isValue, ↓reduceIte, h10, h11, show ¬ ((11 : Fin 22) = 16) by decide,
    show ¬ ((11 : Fin 22) = 15) by decide, loopC_eq]
  ring

theorem cnt_cbody (M : ℕ) (s : Tape.Store 22) (K B C : ℕ) (h9 : s 9 = ones K)
    (h10 : s 10 = ones B) (h11 : s 11 = ones C) : cnt M cbody s = Rb M K B C := by
  have hpre : ∀ c : Fin 22, c = 10 ∨ c = 11 →
      run cmpP (run (.loop 16 (.prim (.tail 19))) (run (.prim (.copy 16 9))
        (run (.prim (.carry takeOp' 20 19)) s))) c = s c := by
    intro c hc
    have h1 : cmpP.Preserves c := by
      rcases hc with rfl | rfl <;> exact preserves_of_preservesB (by decide)
    have h2 : (Prog.loop 16 (.prim (.tail 19)) : Prog 22).Preserves c := by
      rcases hc with rfl | rfl <;> exact preserves_of_preservesB (by decide)
    have h3 : (Prog.prim (.copy 16 9) : Prog 22).Preserves c := by
      rcases hc with rfl | rfl <;> exact preserves_of_preservesB (by decide)
    have h4 : (Prog.prim (.carry takeOp' 20 19) : Prog 22).Preserves c := by
      rcases hc with rfl | rfl <;> exact preserves_of_preservesB (by decide)
    rw [run_eq_of_preserves cmpP rfl h1, run_eq_of_preserves (.loop 16 (.prim (.tail 19))) rfl h2,
      run_eq_of_preserves (.prim (.copy 16 9)) rfl h3,
      run_eq_of_preserves (.prim (.carry takeOp' 20 19)) rfl h4]
  rw [cbody, cnt_seq, cnt_seq, cnt_seq, cnt_seq, cnt_prim, cnt_prim, cnt_loop_prim, cnt_cmpP,
    cnt_idleP M _ B C ((hpre 10 (Or.inl rfl)).trans h10) ((hpre 11 (Or.inr rfl)).trans h11)]
  simp only [run_prim, Prim.apply, Function.update_apply]
  simp only [Fin.isValue, ↓reduceIte, h9, show ¬ ((9 : Fin 22) = 20) by decide, loopC_eq, Rb,
    Prim.pad]
  ring

/-! ### The rounds -/

theorem cnt_partB (M : ℕ) (s : Tape.Store 22) (K B C P : ℕ) (h9 : s 9 = ones K)
    (h10 : s 10 = ones B) (h11 : s 11 = ones C) (h14 : s 14 = ones P) :
    cnt M partB s = (2 * M + 3) + (1 + if P = 0 then 1 else P * (2 * M + 4 + Rb M K B C)) := by
  rw [partB, cnt_seq, cnt_prim]
  set s' := run (.prim (.copy 17 14)) s with hs'
  have e : ∀ c : Fin 22, c ≠ 17 → s' c = s c := fun c hc => by
    simp [hs', run_prim, Prim.apply, hc]
  have hpres : ∀ c : Fin 22, c = 9 ∨ c = 10 ∨ c = 11 → ∀ j,
      tailAt 17 ((roundStep 17 cbody)^[j] s') c = s c := by
    intro c hc j
    have hp : cbody.Preserves c := by
      rcases hc with rfl | rfl | rfl <;> exact preserves_of_preservesB (by decide)
    have h17 : (17 : Fin 22) ≠ c := by rcases hc with rfl | rfl | rfl <;> decide
    rw [tailAt, Function.update_of_ne (Ne.symm h17),
      iterate_preserves 17 c cbody rfl hp h17 s' j, e c (Ne.symm h17)]
  rw [cnt_loop_const M 17 cbody s' (R := Rb M K B C) fun j _ =>
    cnt_cbody M _ K B C ((hpres 9 (Or.inl rfl) j).trans h9)
      ((hpres 10 (Or.inr (Or.inl rfl)) j).trans h10) ((hpres 11 (Or.inr (Or.inr rfl)) j).trans h11)]
  have h17 : s' 17 = ones P := by simp [hs', run_prim, Prim.apply, h14]
  simp only [h17, List.replicate_eq_nil_iff, List.length_replicate, Prim.pad, Nat.add_zero]

theorem f1_partB : F1 partB := by decide

theorem time_partB_le (s : Tape.Store 22) {M : ℕ} (hM : 1 ≤ M) (hs : maxLen s ≤ M) :
    exactTime partB s ≤ cnt M partB s :=
  exactTime_le_cnt _ _ (maxLe_of_f1 hM partB f1_partB s hs)

theorem time_partB_ge (s : Tape.Store 22) (c : Fin 22) (hc : partB.Preserves c) :
    cnt (s c).length partB s ≤ exactTime partB s :=
  cnt_le_exactTime _ _ (maxGe_of_preserves partB rfl hc s)

/-! ### The setup -/

/-- A bound on every word of the setup and the rounds. -/
def Mu (B : Bs) : ℕ := B.a0.length + B.a1.length + B.a2.length + B.a3.length + B.a4.length +
  B.a5.length + B.n + B.N + B.n * B.N + B.K + B.bB + B.bC + 2

theorem maxLen_SA (B : Bs) (l7 l8 l15 l16 l17 l18 l19 l20 l21 : List Bool)
    (h : ∀ l ∈ [l7, l8, l15, l16, l17, l18, l19, l20, l21], l.length ≤ Mu B) :
    maxLen (SA B l7 l8 l15 l16 l17 l18 l19 l20 l21) ≤ Mu B := by
  refine maxLen_ofList_le fun x hx => ?_
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (simp; done)
    | (apply h; simp; done)
    | (simp [Mu] <;> omega)

/-- `20 (|src| + val + 1)(M + 1)`, the bound of `unaryB`, below `20 (2 M + 1)(M + 1)`. -/
theorem unary_bound {a v M : ℕ} (ha : a ≤ M) (hv : v ≤ M) :
    20 * (a + v + 1) * (M + 1) ≤ 20 * (2 * M + 1) * (M + 1) :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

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

theorem unary_sq (M : ℕ) : 20 * (2 * M + 1) * (M + 1) ≤ 40 * ((M + 1) * (M + 1)) := by nlinarith

theorem time_units (B : Bs) : exactTime units (S0 B) ≤ 220 * (Mu B + 1) * (Mu B + 1) := by
  set M := Mu B with hM
  have hb : B.a0.length + B.a1.length + B.a2.length + B.a3.length + B.a4.length + B.a5.length +
      B.n + B.N + B.n * B.N + B.K + B.bB + B.bC + 2 = M := rfl
  have m0 : maxLen (S0 B) ≤ M := maxLen_ofList_le (by
    intro x hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  set U1 := Function.update (S0 B) 9 (ones B.K)
  set U2 := Function.update U1 10 (ones B.bB)
  set U3 := Function.update U2 11 (ones B.bC)
  set U4 := Function.update U3 12 (ones B.n)
  set U5 := Function.update U4 13 (ones B.N)
  have m1 : maxLen U1 ≤ M := maxLen_update_le _ _ _ m0 (by simp; omega)
  have m2 : maxLen U2 ≤ M := maxLen_update_le _ _ _ m1 (by simp; omega)
  have m3 : maxLen U3 ≤ M := maxLen_update_le _ _ _ m2 (by simp; omega)
  have m4 : maxLen U4 ≤ M := maxLen_update_le _ _ _ m3 (by simp; omega)
  have m5 : maxLen U5 ≤ M := maxLen_update_le _ _ _ m4 (by simp; omega)
  have r1 : run (unaryB 2 6 7 9 8) (S0 B) = U1 :=
    run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ rfl rfl rfl rfl
  have r2 : run (unaryB 3 6 7 10 8) U1 = U2 :=
    run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ rfl rfl rfl rfl
  have r3 : run (unaryB 4 6 7 11 8) U2 = U3 :=
    run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ rfl rfl rfl rfl
  have r4 : run (unaryB 0 6 7 12 8) U3 = U4 :=
    run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ rfl rfl rfl rfl
  have r5 : run (unaryB 1 6 7 13 8) U4 = U5 :=
    run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ rfl rfl rfl rfl
  have t1 := (exactTime_unaryB_le (src := 2) (rem := 6) (cnt' := 7) (dst := 9) (tmp := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (S0 B) rfl rfl rfl rfl m0 (show B.K ≤ M by omega)).trans
    (unary_bound (by simp; omega) (show B.K ≤ M by omega))
  have t2 := (exactTime_unaryB_le (src := 3) (rem := 6) (cnt' := 7) (dst := 10) (tmp := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) U1 rfl rfl rfl rfl m1 (show B.bB ≤ M by omega)).trans
    (unary_bound (by simp [U1]; omega) (show B.bB ≤ M by omega))
  have t3 := (exactTime_unaryB_le (src := 4) (rem := 6) (cnt' := 7) (dst := 11) (tmp := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) U2 rfl rfl rfl rfl m2 (show B.bC ≤ M by omega)).trans
    (unary_bound (by simp [U2, U1]; omega) (show B.bC ≤ M by omega))
  have t4 := (exactTime_unaryB_le (src := 0) (rem := 6) (cnt' := 7) (dst := 12) (tmp := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) U3 rfl rfl rfl rfl m3 (show B.n ≤ M by omega)).trans
    (unary_bound (by simp [U3, U2, U1]; omega) (show B.n ≤ M by omega))
  have t5 := (exactTime_unaryB_le (src := 1) (rem := 6) (cnt' := 7) (dst := 13) (tmp := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) U4 rfl rfl rfl rfl m4 (show B.N ≤ M by omega)).trans
    (unary_bound (by simp [U4, U3, U2, U1]; omega) (show B.N ≤ M by omega))
  have h12 : U5 12 = ones B.n := by simp [U5, U4]
  have h13 : U5 13 = ones B.N := by simp [U5]
  have h14 : U5 14 = [] := by simp [U5, U4, U3, U2, U1]
  have h7 : U5 7 = [] := by simp [U5, U4, U3, U2, U1]
  have t6 : exactTime (ExpLUTArith.rep 12 13 7 14 true) U5 ≤
      cnt M (ExpLUTArith.rep 12 13 7 14 true) U5 :=
    exactTime_le_cnt _ _ (ExpLUTArith.maxLe_rep (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) true U5 h7 m5 (by rw [h12, h13, h14]; simp; omega))
  rw [ExpLUTArith.cnt_rep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    true M U5 h7, h12, h13] at t6
  have c6 := rep_bound B.n B.N M (by omega) (by omega)
  have t6' := le_trans t6 c6
  have hX := unary_sq M
  have hZ : 220 * (M + 1) * (M + 1) = 220 * ((M + 1) * (M + 1)) := by ring
  rw [units, exactTime_seq, r1, exactTime_seq, r2, exactTime_seq, r3, exactTime_seq, r4,
    exactTime_seq, r5, hZ]
  clear_value U1 U2 U3 U4 U5
  generalize (M + 1) * (M + 1) = Q at hX t6'
  generalize 20 * (2 * M + 1) * (M + 1) = X at hX t1 t2 t3 t4 t5
  omega

/-! ### The threshold word and the queue -/

theorem lb_tbody (x : ℕ) : lenBound tbody x ≤ x + 1 := by
  simp only [tbody, tsel, teq, lenBound, Prim.grow]; omega

theorem tb_tbody (x : ℕ) : timeBound tbody x ≤ 20 * x + 60 := by
  simp only [tbody, tsel, teq, timeBound, lenBound, Prim.grow, Prim.pad]; omega

theorem tb_thr (L : ℕ) : timeBound thr L ≤ 100 * (L + 2) * (L + 2) := by
  simp only [thr, thrPre, thrPost, timeBound.eq_3, lenBound.eq_3, timeBound.eq_1, lenBound.eq_1,
    Prim.grow, Prim.pad, Nat.add_zero]
  have a1 := timeBound_loop_le (8 : Fin 22) (.prim (.tail 15)) 0 2 3
    (fun x => by simp [lenBound, Prim.grow]) (fun x => by simp [timeBound, Prim.pad]) (L + 1)
  have a2 := lenBound_loop_le (8 : Fin 22) (.prim (.tail 15)) 0
    (fun x => by simp [lenBound, Prim.grow]) (L + 1)
  generalize lenBound (Prog.loop (8 : Fin 22) (.prim (.tail 15))) (L + 1) = y at *
  have a3 := timeBound_loop_le (7 : Fin 22) tbody 1 20 60 lb_tbody tb_tbody y
  have a4 := lenBound_loop_le (7 : Fin 22) tbody 1 lb_tbody y
  generalize timeBound (Prog.loop (8 : Fin 22) (.prim (.tail 15))) (L + 1) = t1 at *
  generalize lenBound (Prog.loop (7 : Fin 22) tbody) y = z at *
  generalize timeBound (Prog.loop (7 : Fin 22) tbody) y = t2 at *
  have hy : y ≤ L + 1 := by omega
  have p1 := Nat.mul_le_mul hy (show (2 + 20) * (y + 1 * y) + 60 + 4 ≤
    (2 + 20) * ((L + 1) + 1 * (L + 1)) + 60 + 4 by omega)
  simp only [zero_mul, add_zero, one_mul] at a1 a3
  nlinarith

/-! ### The whole program -/

theorem time_partA (B : Bs) : exactTime partA (S0 B) ≤
    220 * (Mu B + 1) * (Mu B + 1) + 100 * (Mu B + 2) * (Mu B + 2) + 12 * Mu B + 30 := by
  have e : exactTime partA (S0 B) = exactTime units (S0 B) + (exactTime thr (run units (S0 B)) +
      exactTime init (run thr (run units (S0 B)))) := rfl
  rw [e, run_units, run_thr]
  have h1 := time_units B
  have hs1 := maxLen_SA B [] [] [] [] [] [] [] [] [] (by simp)
  have h2 := (exactTime_le_timeBound thr rfl _ _ hs1).trans (tb_thr _)
  have hs2 := maxLen_SA B [] [] [] [] [] (tw B.bB B.bC B.K) [] [] [] (by simp [Mu]; omega)
  have h3 := exactTime_le_timeBound init rfl _ _ hs2
  have h3' : timeBound init (Mu B) ≤ 6 * Mu B + 30 := by
    simp only [init, timeBound, lenBound, Prim.pad, Prim.grow]; omega
  clear e
  omega

/-- The store after the setup. -/
abbrev sA (B : Bs) : Tape.Store 22 :=
  SA B [] [] [] [] [] (tw B.bB B.bC B.K) B.a5 (ones B.K) [true]

theorem exactTime_prog (B : Bs) : exactTime prog (S0 B) =
    exactTime partA (S0 B) + exactTime partB (sA B) + exactTime finC (run partB (sA B)) := by
  unfold sA; rw [← run_partA]; rfl

theorem cnt_partB_sA (B : Bs) (M : ℕ) : cnt M partB (sA B) = (2 * M + 3) +
    (1 + if B.n * B.N = 0 then 1 else B.n * B.N * (2 * M + 4 + Rb M B.K B.bB B.bC)) :=
  cnt_partB M _ B.K B.bB B.bC (B.n * B.N) (by simp [SA]) (by simp [SA]) (by simp [SA])
    (by simp [SA])

theorem time_prog_le (B : Bs) : exactTime prog (S0 B) ≤
    220 * (Mu B + 1) * (Mu B + 1) + 100 * (Mu B + 2) * (Mu B + 2) + 12 * Mu B + 30 +
      ((2 * Mu B + 3) + (1 + if B.n * B.N = 0 then 1 else
        B.n * B.N * (2 * Mu B + 4 + Rb (Mu B) B.K B.bB B.bC))) + 22 * (2 * (Mu B + 22) + 3) := by
  have hM : 1 ≤ Mu B := by simp only [Mu]; omega
  have hs : maxLen (sA B) ≤ Mu B := maxLen_SA B _ _ _ _ _ _ _ _ _ (by simp [Mu]; omega)
  have hB := time_partB_le (sA B) hM hs
  rw [cnt_partB_sA] at hB
  have hF := exactTime_line_le (.copy 0 21) [.clear 1, .clear 2, .clear 3, .clear 4, .clear 5,
    .clear 6, .clear 7, .clear 8, .clear 9, .clear 10, .clear 11, .clear 12, .clear 13, .clear 14,
    .clear 15, .clear 16, .clear 17, .clear 18, .clear 19, .clear 20, .clear 21] _
    (maxLen_run_f1 hM partB f1_partB _ hs)
  simp only [List.length_cons, List.length_nil] at hF
  have hA := time_partA B
  rw [exactTime_prog, finC]
  omega

theorem loopC_ge (M L : ℕ) : L * (4 * M) ≤ loopC M L := by
  simp only [loopC]; split_ifs with h
  · simp [h]
  · nlinarith

theorem lower_arith (P K B C m : ℕ) : P * ((K + B + C + 1) * m) ≤
    (2 * m + 3) + (1 + if P = 0 then 1 else P * (2 * m + 4 + Rb m K B C)) := by
  split_ifs with h
  · simp [h]
  · have h1 := loopC_ge m K
    have h2 := loopC_ge m B
    have h3 := loopC_ge m C
    have : (K + B + C + 1) * m ≤ 2 * m + 4 + Rb m K B C := by simp only [Rb]; nlinarith
    have := Nat.mul_le_mul_left P this
    omega

theorem time_prog_ge1 (B : Bs) (c : Fin 22) (hc : partB.Preserves c) :
    B.n * B.N * ((B.K + B.bB + B.bC + 1) * (sA B c).length) ≤ exactTime prog (S0 B) := by
  have h := time_partB_ge (sA B) c hc
  rw [cnt_partB_sA] at h
  have := lower_arith (B.n * B.N) B.K B.bB B.bC (sA B c).length
  rw [exactTime_prog]
  omega

theorem time_prog_ge (B : Bs) (ha5 : B.a5.length = B.n * B.N * B.K) :
    B.n * B.N * (B.K + B.bB + B.bC + 1) * (B.n * B.N * B.K + B.n * B.N + B.bB + B.bC) ≤
      4 * exactTime prog (S0 B) := by
  have h5 := time_prog_ge1 B 5 (preserves_of_preservesB (by decide))
  have h10 := time_prog_ge1 B 10 (preserves_of_preservesB (by decide))
  have h11 := time_prog_ge1 B 11 (preserves_of_preservesB (by decide))
  have h14 := time_prog_ge1 B 14 (preserves_of_preservesB (by decide))
  have e5 : (sA B 5).length = B.n * B.N * B.K := by simp [SA, ha5]
  have e10 : (sA B 10).length = B.bB := by simp [SA]
  have e11 : (sA B 11).length = B.bC := by simp [SA]
  have e14 : (sA B 14).length = B.n * B.N := by simp [SA]
  rw [e5] at h5; rw [e10] at h10; rw [e11] at h11; rw [e14] at h14
  have : B.n * B.N * (B.K + B.bB + B.bC + 1) * (B.n * B.N * B.K + B.n * B.N + B.bB + B.bC) =
      B.n * B.N * ((B.K + B.bB + B.bC + 1) * (B.n * B.N * B.K)) +
      B.n * B.N * ((B.K + B.bB + B.bC + 1) * (B.n * B.N)) +
      B.n * B.N * ((B.K + B.bB + B.bC + 1) * B.bB) +
      B.n * B.N * ((B.K + B.bB + B.bC + 1) * B.bC) := by ring
  omega

end InBoxTM

end AdvancedCryptography.ExpLUT.Arch
