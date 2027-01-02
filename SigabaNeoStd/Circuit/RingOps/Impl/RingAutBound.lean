import SigabaNeoStd.Circuit.RingOps.Impl.RingAutTime

/-!
# `Aut` on column primitives: bounds on the steps of the setup

Upper bounds on the steps of the parameter blocks (`time_setE`, `time_setG`, ...), each charged with
a bound `L` on every word.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

namespace AutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.Automorphism
open SigabaNeo.Lattices (gGen)

theorem cnt_seq' (M : ℕ) (p q : Prog 59) (s : Tape.Store 59) :
    cnt M (.seq p q) s = cnt M p s + cnt M q (run p s) := rfl

theorem cnt_prim' (M : ℕ) (p : Prim 59) (s : Tape.Store 59) :
    cnt M (.prim p) s = 2 * (M + p.pad) + 3 := rfl

theorem cnt_cloopP (M : ℕ) (C W : Fin 59) (q : Prim 59) (s : Tape.Store 59) :
    cnt M (cloop C W (.prim q)) s ≤ 2 * M + 5 + (s W).length * (4 * M + 9) := by
  have := cnt_cloop_le M C W (.prim q) (2 * (M + 1) + 3) (fun t => by
    cases q <;> simp [cnt, Prim.pad]) s
  have e : 2 * M + 4 + (2 * (M + 1) + 3) = 4 * M + 9 := by ring
  rw [e] at this; exact this

theorem cnt_setE_le (M : ℕ) (s : Tape.Store 59) :
    cnt M setE s ≤ 200 * ((s 3).length + (s 4).length + 1) * (M + 1) := by
  have hp : ∀ t : Tape.Store 59, (run (cloop 27 4 (.prim (.cons 24 false))) t) 3 = t 3 :=
    fun t => run_eq_of_preserves (cloop 27 4 (.prim (.cons 24 false))) rfl
      (preserves_of_preservesB (by decide)) t
  have hlf := cnt_le_loopFree M (.ifBlank 5 (.prim (.copy 15 25))
      (.seq (.prim (.copy 26 5)) (.seq (.prim (.tail 26)) (.ifBlank 26 subE (.prim (.copy 15 25))))))
    (by simp [seqs, LoopFree, subE, sub, setZero])
  have hlf' := hlf
  have hpc : pcount (.ifBlank 5 (.prim (.copy 15 25))
      (.seq (.prim (.copy 26 5)) (.seq (.prim (.tail 26)) (.ifBlank 26 subE (.prim (.copy 15 25))))) :
        Prog 59) ≤ 20 := by decide
  simp only [setE, seqs, cnt_seq', cnt_prim', Prim.pad]
  have h1 := cnt_cloopP M 27 4 (.cons 24 false)
    (run (.prim (.copy 25 4)) (run (.prim (.copy 24 3)) s))
  have h2 := cnt_cloopP M 27 3 (.cons 25 false) (run (cloop 27 4 (.prim (.cons 24 false)))
    (run (.prim (.copy 25 4)) (run (.prim (.copy 24 3)) s)))
  have e4 : (run (.prim (.copy 25 4)) (run (.prim (.copy 24 3)) s)) 4 = s 4 := by simp
  have e3 : (run (.prim (.copy 25 4)) (run (.prim (.copy 24 3)) s)) 3 = s 3 := by simp
  rw [e4] at h1
  rw [hp, e3] at h2
  have h3 := hlf (run (.prim (.cons 25 false)) (run (.prim (.cons 24 false))
    (run (cloop 27 3 (.prim (.cons 25 false))) (run (cloop 27 4 (.prim (.cons 24 false)))
      (run (.prim (.copy 25 4)) (run (.prim (.copy 24 3)) s))))))
  have k1 : (s 4).length * (4 * M + 9) ≤ 9 * ((s 4).length * (M + 1)) := by nlinarith
  have k2 : (s 3).length * (4 * M + 9) ≤ 9 * ((s 3).length * (M + 1)) := by nlinarith
  have k3 : 200 * ((s 3).length + (s 4).length + 1) * (M + 1) =
      200 * ((s 3).length * (M + 1)) + 200 * ((s 4).length * (M + 1)) + 200 * (M + 1) := by ring
  have h5 : pcount (.ifBlank 5 (.prim (.copy 15 25))
      (.seq (.prim (.copy 26 5)) (.seq (.prim (.tail 26)) (.ifBlank 26 subE (.prim (.copy 15 25))))) :
        Prog 59) * (2 * M + 5) ≤ 20 * (2 * M + 5) := Nat.mul_le_mul_right _ hpc
  rw [k3]
  omega

theorem eT_seq (p q : Prog 59) (s : Tape.Store 59) :
    exactTime (.seq p q) s = exactTime p s + exactTime q (run p s) := rfl

theorem eT_ifBlank (i : Fin 59) (p q : Prog 59) (s : Tape.Store 59) :
    exactTime (.ifBlank i p q) s = 1 + if s i = [] then exactTime p s else exactTime q s := rfl

theorem eT_noGrow (p : Prog 59) (hp : p.NoGrow) {L : ℕ} {s : Tape.Store 59} (hs : maxLen s ≤ L) :
    exactTime p s ≤ cnt L p s := exactTime_le_cnt p s (maxLe_of_noGrow p hp s hs)

theorem time_setE (s : Tape.Store 59) {L : ℕ} (hs : maxLen s ≤ L) :
    exactTime setE s ≤ 200 * ((s 3).length + (s 4).length + 1) * (4 * L + 11) := by
  have hb : lenBound setE L ≤ 4 * L + 10 := by
    simp [setE, seqs, cloop, lenBound, Prim.grow, iterMax_add_one, subE, sub, setZero]; omega
  refine (exactTime_le_cnt _ _ (maxLe_lenBound setE rfl L s hs)).trans
    ((cnt_setE_le _ s).trans ?_)
  exact Nat.mul_le_mul_left _ (by omega)

theorem time_unary (s : Tape.Store 59) {src dst : Fin 59} (h1 : src ≠ 7) (h2 : src ≠ 8)
    (h3 : src ≠ dst) (h4 : src ≠ 9) (h6 : (7 : Fin 59) ≠ dst) (h8 : (8 : Fin 59) ≠ dst)
    (h10 : dst ≠ 9) (r : s 7 = []) (c : s 8 = []) (d : s dst = []) (e : s 9 = []) {L : ℕ}
    (hM : maxLen s ≤ L) (hv : bitsVal (s src) ≤ L) :
    exactTime (unaryB src 7 8 dst 9) s ≤ 20 * ((s src).length + bitsVal (s src) + 1) * (L + 1) :=
  (exactTime_le_cnt _ _ (maxLe_unaryB h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10
    s r c d e hM hv)).trans
    (cnt_unaryB_le h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10 s r c d e L)

theorem time_setU (t : Tape.Store 59) {N K L : ℕ} (h1 : t 1 = pw N) (h2 : t 2 = pw K)
    (h12 : t 12 = bw (Nat.size N + 3) (2 * N)) (h7 : t 7 = []) (h8 : t 8 = []) (h9 : t 9 = [])
    (h30 : t 30 = []) (h31 : t 31 = []) (h32 : t 32 = []) (hM : maxLen t ≤ L) (hKL : K ≤ L)
    (hNL : 2 * N ≤ L) :
    exactTime setU t ≤ 20 * (Nat.size K + K + 1) * (L + 1) + 20 * (Nat.size N + N + 1) * (L + 1) +
      20 * (Nat.size N + 3 + 2 * N + 1) * (L + 1) := by
  have hQ' : 2 * N < 2 ^ (Nat.size N + 3) := two_mul_lt_size3 N
  have r1 := run_unaryB' t (src := 2) (dst := 30) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h7 h8 h30 h9
  rw [h2, bitsVal_pw] at r1
  set t1 := Function.update t 30 (rep K)
  have r2 := run_unaryB' t1 (src := 1) (dst := 31) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [t1, h7]) (by simp [t1, h8]) (by simp [t1, h31])
    (by simp [t1, h9])
  rw [show t1 1 = pw N by simp [t1, h1], bitsVal_pw] at r2
  set t2 := Function.update t1 31 (rep N)
  have m1 : maxLen t1 ≤ L := maxLen_update_le _ _ _ hM (by simpa using hKL)
  have m2 : maxLen t2 ≤ L := maxLen_update_le _ _ _ m1 (by simp; omega)
  have e : exactTime setU t = exactTime (unaryB 2 7 8 30 9) t + exactTime (unaryB 1 7 8 31 9)
      (run (unaryB 2 7 8 30 9) t) + exactTime (unaryB 12 7 8 32 9)
        (run (unaryB 1 7 8 31 9) (run (unaryB 2 7 8 30 9) t)) := by
    simp only [setU, seqs, eT_seq]; ring
  rw [e, r1, r2]
  have a1 := time_unary t (src := 2) (dst := 30) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h7 h8 h30 h9 hM (by rw [h2, bitsVal_pw]; exact hKL)
  have a2 := time_unary t1 (src := 1) (dst := 31) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [t1, h7]) (by simp [t1, h8]) (by simp [t1, h31])
    (by simp [t1, h9]) m1 (by simp [t1, h1, bitsVal_pw]; omega)
  have a3 := time_unary t2 (src := 12) (dst := 32) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [t2, t1, h7]) (by simp [t2, t1, h8])
    (by simp [t2, t1, h32]) (by simp [t2, t1, h9]) m2
    (by simp [t2, t1, h12, bitsVal_bw hQ']; omega)
  rw [h2, bitsVal_pw, Component.length_bitsBE] at a1
  rw [show t1 1 = pw N by simp [t1, h1], bitsVal_pw, Component.length_bitsBE] at a2
  rw [show t2 12 = bw (Nat.size N + 3) (2 * N) by simp [t2, t1, h12], bitsVal_bw hQ',
    length_bw] at a3
  omega

theorem pow_size_le {N : ℕ} (hN : 1 ≤ N) : 2 ^ Nat.size N ≤ 2 * N := by
  by_contra h
  have hs : 1 ≤ Nat.size N := Nat.size_pos.mpr (by omega)
  have : N < 2 ^ (Nat.size N - 1) := by
    have e : 2 ^ Nat.size N = 2 * 2 ^ (Nat.size N - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have := Nat.size_le.mpr this
  omega

theorem eT_prim_le (p : Prim 59) (hp : p.pad = 0) {L : ℕ} {s : Tape.Store 59}
    (hs : maxLen s ≤ L) : exactTime (.prim p) s ≤ 2 * L + 3 := by
  show 2 * (maxLen s + p.pad) + 3 ≤ _
  omega

theorem time_divG (u : Tape.Store 59) {N W L : ℕ} (h3 : u 3 = pw W) (h7 : u 7 = []) (h8 : u 8 = [])
    (h9 : u 9 = []) (h32 : u 32 = rep (2 * N)) (h33 : u 33 = []) (hM : maxLen u ≤ L) (hW : W ≤ L) :
    exactTime divG u ≤ 20 * (Nat.size W + W + 1) * (L + 1) + 5 * (2 * L + 5) +
      2 * N * (2 * L + 4 + 10 * (2 * L + 5)) := by
  have r1 : run (unaryB 3 7 8 33 9) u = Function.update u 33 (rep W) := by
    rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) u h7 h8 h33 h9, h3, bitsVal_pw]
  have a1 := time_unary u (src := 3) (dst := 33) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h7 h8 h33 h9 hM (by rw [h3, bitsVal_pw]; exact hW)
  rw [h3, bitsVal_pw, Component.length_bitsBE] at a1
  have m1 : maxLen (Function.update u 33 (rep W)) ≤ L := maxLen_update_le _ _ _ hM (by simpa)
  have e : exactTime divG u = exactTime (unaryB 3 7 8 33 9) u +
      exactTime (seqs (.prim (.copy 34 33)) [cloop 35 32 divBody, .prim (.clear 33),
        .prim (.clear 34)]) (run (unaryB 3 7 8 33 9) u) := rfl
  rw [e, r1]
  have a2 := eT_noGrow (seqs (.prim (.copy 34 33)) [cloop 35 32 divBody, .prim (.clear 33),
    .prim (.clear 34)]) (by decide) m1
  have hdb : ∀ t : Tape.Store 59, cnt L divBody t ≤ 10 * (2 * L + 5) := fun t =>
    (cnt_le_loopFree L divBody (by simp [divBody, skip, add, LoopFree]) t).trans
      (Nat.mul_le_mul_right _ (by decide))
  have a3 := cnt_cloop_le L 35 32 divBody _ hdb (run (.prim (.copy 34 33))
    (Function.update u 33 (rep W)))
  have e32 : (run (.prim (.copy 34 33)) (Function.update u 33 (rep W))) 32 = rep (2 * N) := by
    simp [h32]
  rw [e32, List.length_replicate] at a3
  have e2 : cnt L (seqs (.prim (.copy 34 33)) [cloop 35 32 divBody, .prim (.clear 33),
      .prim (.clear 34)]) (Function.update u 33 (rep W)) = 3 * (2 * L + 3) + cnt L (cloop 35 32 divBody)
        (run (.prim (.copy 34 33)) (Function.update u 33 (rep W))) := by
    simp only [seqs, cnt_seq', cnt_prim', Prim.pad]; ring
  omega

theorem time_setG (t : Tape.Store 59) {N W L : ℕ} (hN : 1 ≤ N) (h1 : t 1 = pw N)
    (h3 : t 3 = pw W) (h12 : t 12 = bw (Nat.size N + 3) (2 * N))
    (h13 : t 13 = bw (Nat.size N + 3) 1) (h32 : t 32 = rep (2 * N)) (h7 : t 7 = [])
    (h8 : t 8 = []) (h9 : t 9 = []) (h20 : t 20 = []) (h26 : t 26 = []) (h28 : t 28 = [])
    (h29 : t 29 = []) (h33 : t 33 = []) (h34 : t 34 = []) (h35 : t 35 = []) (hM : maxLen t ≤ L)
    (hL : 4 * N + Nat.size N + 3 ≤ L) :
    exactTime setG t ≤ 1000 * (N + Nat.size N + 1) * (L + 1) := by
  have hsN : Nat.size N ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
  have hsW : Nat.size W ≤ L := by
    have := length_le_maxLen t 3; rw [h3, Component.length_bitsBE] at this; omega
  have h4N := pow_size_le hN
  have hr := run_setG1 t hN h1 h3 h13 h32 h7 h8 h9 h26 h28 h29 h33 h34 h35
  set t2 := Function.update t 14 (bw (Nat.size N + 3) (gGen N W)) with ht2
  have m2 : maxLen t2 ≤ L := maxLen_update_le _ _ _ hM (by simp; omega)
  have aC := (eT_noGrow (condSub 14 12 20) (by decide) m2).trans
    (cnt_le_loopFree L (condSub 14 12 20) (by simp [condSub, LoopFree, sub]) t2)
  have hpc : pcount (condSub 14 12 20 : Prog 59) ≤ 10 := by decide
  have aC' : exactTime (condSub 14 12 20) t2 ≤ 10 * (2 * L + 5) :=
    aC.trans (Nat.mul_le_mul_right _ hpc)
  set t1 := Function.update t 14 (t 13) with ht1
  have m1 : maxLen t1 ≤ L := maxLen_update_le _ _ _ hM (by rw [h13]; simp; omega)
  have e : exactTime setG t = exactTime (.prim (.copy 14 13)) t + exactTime (.ifBlank 3 skip
      (seqs (.prim (.copy 28 3)) [cloop 29 1 (.prim (.tail 28)), .prim (.tail 28),
        .ifBlank 28 divG skip, .prim (.clear 28)])) t1 + exactTime (condSub 14 12 20) t2 := by
    rw [← hr]
    simp only [setG, seqs]
    rw [eT_seq, eT_seq, ← Nat.add_assoc]
    rfl
  rw [e]
  have a0 := eT_prim_le (.copy 14 13) rfl hM
  -- the branch
  have aB : exactTime (.ifBlank 3 skip
      (seqs (.prim (.copy 28 3)) [cloop 29 1 (.prim (.tail 28)), .prim (.tail 28),
        .ifBlank 28 divG skip, .prim (.clear 28)])) t1 ≤
      1 + 10 * (2 * L + 5) + Nat.size N * (4 * L + 9) + 20 * (Nat.size N + 4 * N + 2) * (L + 1) +
        2 * N * (2 * L + 4 + 10 * (2 * L + 5)) := by
    rw [eT_ifBlank]
    split_ifs with hb
    · have := eT_prim_le (.clear 26) rfl m1; simp only [skip]; omega
    · have hW0 : W ≠ 0 := fun h => hb (by simp [t1, h3, h, pw_zero])
      set u1 := Function.update t1 28 (pw W) with hu1
      have mu1 : maxLen u1 ≤ L := maxLen_update_le _ _ _ m1 (by simp; omega)
      have r2 : run (cloop 29 1 (.prim (.tail 28))) u1 =
          Function.update u1 28 ((pw W).drop (Nat.size N)) := by
        rw [run_cloop_tail (by decide) _ (by simp [u1, t1, h29])]
        simp [u1, t1, h1]
      set u3 := Function.update u1 28 ((pw W).drop (Nat.size N + 1)) with hu3
      have mu3 : maxLen u3 ≤ L := maxLen_update_le _ _ _ mu1 (by simp; omega)
      have r3 : run (.prim (.tail 28)) (Function.update u1 28 ((pw W).drop (Nat.size N))) = u3 := by
        simp [u3, List.tail_drop]
      have e1 : exactTime (seqs (.prim (.copy 28 3)) [cloop 29 1 (.prim (.tail 28)),
          .prim (.tail 28), .ifBlank 28 divG skip, .prim (.clear 28)]) t1 =
          exactTime (.prim (.copy 28 3)) t1 + exactTime (cloop 29 1 (.prim (.tail 28))) u1 +
            exactTime (.prim (.tail 28)) (Function.update u1 28 ((pw W).drop (Nat.size N))) +
            exactTime (.ifBlank 28 divG skip) u3 +
            exactTime (.prim (.clear 28)) (run (.ifBlank 28 divG skip) u3) := by
        simp only [seqs, eT_seq]
        rw [show run (.prim (.copy 28 3)) t1 = u1 by simp [u1, t1, h3], r2, r3]
        ring
      rw [e1]
      have b1 := eT_prim_le (.copy 28 3) rfl m1
      have b2 := (eT_noGrow (cloop 29 1 (.prim (.tail 28))) (by decide) mu1).trans
        (cnt_cloopP L 29 1 (.tail 28) u1)
      rw [show (u1 1).length = Nat.size N by simp [u1, t1, h1]] at b2
      have b3 := eT_prim_le (.tail 28) rfl (s := Function.update u1 28 ((pw W).drop (Nat.size N)))
        (maxLen_update_le _ _ _ mu1 (by simp; omega))
      have hpres : ∀ v : Tape.Store 59, maxLen v ≤ L → maxLen (run (.ifBlank 28 divG skip) v) ≤
          L + 0 ∨ True := fun _ _ => Or.inr trivial
      have b5 : exactTime (.prim (.clear 28)) (run (.ifBlank 28 divG skip) u3) ≤
          2 * (maxLen (run (.ifBlank 28 divG skip) u3)) + 3 := by
        show 2 * (_ + 0) + 3 ≤ _; omega
      have hdiv : maxLen (run (.ifBlank 28 divG skip) u3) ≤ L := by
        rw [run_ifBlank]
        split_ifs with h28'
        · have hs : Nat.size W ≤ Nat.size N + 1 := by
            have := congrArg List.length h28'
            simp [u3, Component.length_bitsBE] at this; omega
          rw [run_divG _ (w := Nat.size N + 2) (W := W) (N := N) (by omega)
            (by have := two_mul_lt_size N; have : 2 ^ (Nat.size N + 1) ≤ 2 ^ (Nat.size N + 2 + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega); omega)
            (by simp [u3, u1, t1, h3]) (by simp [u3, u1, t1, h7]) (by simp [u3, u1, t1, h8])
            (by simp [u3, u1, t1, h9]) (by simp [u3, u1, t1, h32]) (by simp [u3, u1, t1, h13])
            (by simp [u3, u1, t1, h13]) (by simp [u3, u1, t1, h26]) (by simp [u3, u1, t1, h33])
            (by simp [u3, u1, t1, h34]) (by simp [u3, u1, t1, h35])]
          exact maxLen_update_le _ _ _ mu3 (by simp; omega)
        · simp only [skip, run_prim, Prim.apply]
          exact maxLen_update_le _ _ _ mu3 (by simp)
      have b4 : exactTime (.ifBlank 28 divG skip) u3 ≤ 1 + 5 * (2 * L + 5) +
          20 * (Nat.size N + 4 * N + 2) * (L + 1) + 2 * N * (2 * L + 4 + 10 * (2 * L + 5)) := by
        rw [eT_ifBlank]
        split_ifs with h28'
        · have hs : Nat.size W ≤ Nat.size N + 1 := by
            have := congrArg List.length h28'
            simp [u3, Component.length_bitsBE] at this; omega
          have hWl : W ≤ L := by
            have := Nat.lt_size_self W
            have : 2 ^ Nat.size W ≤ 2 ^ (Nat.size N + 1) := Nat.pow_le_pow_right (by norm_num) hs
            rw [pow_succ] at this; omega
          have hW4 : W ≤ 4 * N := by
            have := Nat.lt_size_self W
            have : 2 ^ Nat.size W ≤ 2 ^ (Nat.size N + 1) := Nat.pow_le_pow_right (by norm_num) hs
            rw [pow_succ] at this; omega
          have := time_divG u3 (N := N) (W := W) (L := L) (by simp [u3, u1, t1, h3])
            (by simp [u3, u1, t1, h7]) (by simp [u3, u1, t1, h8]) (by simp [u3, u1, t1, h9])
            (by simp [u3, u1, t1, h32]) (by simp [u3, u1, t1, h33]) mu3 hWl
          have k : 20 * (Nat.size W + W + 1) * (L + 1) ≤ 20 * (Nat.size N + 4 * N + 2) * (L + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          omega
        · have := eT_prim_le (.clear 26) rfl mu3; simp only [skip]; omega
      omega
  have k : 1000 * (N + Nat.size N + 1) * (L + 1) = 1000 * (N * (L + 1)) +
      1000 * (Nat.size N * (L + 1)) + 1000 * (L + 1) := by ring
  have k1 : Nat.size N * (4 * L + 9) ≤ 9 * (Nat.size N * (L + 1)) := by nlinarith
  have k2 : 20 * (Nat.size N + 4 * N + 2) * (L + 1) =
      20 * (Nat.size N * (L + 1)) + 80 * (N * (L + 1)) + 40 * (L + 1) := by ring
  have k3 : 2 * N * (2 * L + 4 + 10 * (2 * L + 5)) ≤ 108 * (N * (L + 1)) := by nlinarith
  omega

theorem time_setZ (t : Tape.Store 59) {N K L : ℕ} (h30 : t 30 = rep K) (h31 : t 31 = rep N)
    (h37 : t 37 = []) (h57 : t 57 = []) (hM : maxLen t ≤ L) (hL : N * K ≤ L) :
    exactTime setZ t ≤ 2 * L + 3 + (2 + N * (4 * L + 10 + K * (4 * L + 9))) + 6 * (2 * (L + 6) + 5) := by
  set t1 := Function.update t 58 (rep N) with ht1
  have m1 : maxLen t1 ≤ L := maxLen_update_le _ _ _ hM
    (by have := (length_le_maxLen t 31).trans hM; rw [h31] at this; simpa using this)
  have hr := run_rep (A := (58 : Fin 59)) (B := 30) (C := 57) (D := 37) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) false t1 (by simp [t1, h57])
  have a1 : exactTime (RingArithmetic.rep 58 30 57 37 false) t1 ≤ 2 + N * (4 * L + 10 + K * (4 * L + 9)) := by
    refine (exactTime_le_cnt _ _ (maxLe_rep (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) false t1 (by simp [t1, h57]) m1 (by simp [t1, h37, h30]; omega))).trans ?_
    rw [cnt_rep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) false L t1
      (by simp [t1, h57])]
    simp only [t1, Function.update_self, Function.update_of_ne (show (30 : Fin 59) ≠ 58 by decide),
      h30, List.length_replicate]
    split_ifs <;> simp_all <;> nlinarith
  set t2 := Function.update (Function.update t1 37 (t1 37 ++ List.replicate ((t1 58).length *
    (t1 30).length) false)) 58 [] with ht2
  have m2 : maxLen t2 ≤ L := maxLen_update_le _ _ _ (maxLen_update_le _ _ _ m1
    (by simp [t1, h37, h30]; omega)) (by simp)
  have a2 := exactTime_le_loopFree (seqs (.prim (.copy 41 37)) [.prim (.copy 42 37),
    .prim (.copy 39 37), .prim (.copy 40 6), .prim (.copy 44 6), setZero 44])
    (by simp [seqs, LoopFree, setZero]) rfl m2
  have hpc : pcount (seqs (.prim (.copy 41 37)) [.prim (.copy 42 37),
    .prim (.copy 39 37), .prim (.copy 40 6), .prim (.copy 44 6), setZero 44] : Prog 59) = 6 := by
    simp [seqs, pcount, setZero]
  rw [hpc] at a2
  have a0 := eT_prim_le (.copy 58 31) rfl hM
  have e : exactTime setZ t = exactTime (.prim (.copy 58 31)) t +
      exactTime (RingArithmetic.rep 58 30 57 37 false) t1 + exactTime (seqs (.prim (.copy 41 37))
        [.prim (.copy 42 37), .prim (.copy 39 37), .prim (.copy 40 6), .prim (.copy 44 6),
          setZero 44]) t2 := by
    rw [← hr, ht1]
    simp only [setZ, crep, seqs, eT_seq, run_seq, run_copy, h31]
  omega

end AutTM

end SigabaNeo.Circuit.RingOps
