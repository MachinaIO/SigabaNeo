import SigabaNeoStd.Circuit.RingOps.Impl.RingAutRunA

/-!
# `Aut` on column primitives: the setup

The runs of the setup blocks of the main branch: the generator reduced modulo `2N`
(`run_setG`), the unary words (`run_setU`, `run_setD`), the zero words and the queue (`run_setZ`),
the mask (`run_setM`) and the Mersenne registers (`run_setK`).
-/

namespace SigabaNeo.Circuit.RingOps

namespace AutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.Automorphism
open SigabaNeo.Lattices (gGen)

theorem run_setG (t : Tape.Store 59) {N W : ℕ} (hN : 1 ≤ N) (h1 : t 1 = pw N) (h3 : t 3 = pw W)
    (h12 : t 12 = bw (Nat.size N + 3) (2 * N)) (h13 : t 13 = bw (Nat.size N + 3) 1)
    (h32 : t 32 = rep (2 * N)) (h7 : t 7 = []) (h8 : t 8 = []) (h9 : t 9 = []) (h20 : t 20 = [])
    (h26 : t 26 = []) (h28 : t 28 = []) (h29 : t 29 = []) (h33 : t 33 = []) (h34 : t 34 = [])
    (h35 : t 35 = []) :
    run setG t = Function.update t 14 (bw (Nat.size N + 3) (gGen N W % (2 * N))) := by
  have e : run setG t = run (condSub 14 12 20) (run (seq (.prim (.copy 14 13)) (.ifBlank 3 skip
      (seqs (.prim (.copy 28 3)) [cloop 29 1 (.prim (.tail 28)), .prim (.tail 28),
        .ifBlank 28 divG skip, .prim (.clear 28)]))) t) := rfl
  rw [e, run_setG1 t hN h1 h3 h13 h32 h7 h8 h9 h26 h28 h29 h33 h34 h35]
  have hQ : 2 * N < 2 ^ (Nat.size N + 2) := lt_of_lt_of_le (two_mul_lt_size N)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hQ' : 2 * N < 2 ^ (Nat.size N + 3) := lt_of_lt_of_le hQ
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hg : gGen N W < 2 ^ (Nat.size N + 3) := lt_of_le_of_lt gGen_le (by
    rw [show Nat.size N + 3 = Nat.size N + 2 + 1 by ring, pow_succ]
    omega)
  obtain ⟨r, hrl, hrv, hr⟩ := run_condSub (t := (14 : Fin 59)) (q := 12) (c := 20) (by decide)
    (by decide) (by decide) (Function.update t 14 (bw (Nat.size N + 3) (gGen N W)))
    (n := Nat.size N + 2) (by simp [length_bw]) (by simp [h12, length_bw])
    (by simp [h12, bitsVal_bw hQ']; exact hQ)
    (by simp [h12, bitsVal_bw hQ', bitsVal_bw hg]; have := @gGen_le N W; omega)
  rw [hr]
  simp only [Function.update_self, Function.update_of_ne (show (12 : Fin 59) ≠ 14 by decide), h12,
    bitsVal_bw hQ', bitsVal_bw hg] at hrv
  rw [eq_bitsBE hrl hrv]
  funext i; simp only [Function.update_apply]; split_ifs <;> simp_all

theorem run_unaryB' (t : Tape.Store 59) {src dst : Fin 59} (h1 : src ≠ 7) (h2 : src ≠ 8)
    (h3 : src ≠ dst) (h4 : src ≠ 9) (h6 : (7 : Fin 59) ≠ dst) (h8 : (8 : Fin 59) ≠ dst)
    (h10 : dst ≠ 9) (r : t 7 = []) (c : t 8 = []) (d : t dst = []) (e : t 9 = []) :
    run (unaryB src 7 8 dst 9) t = Function.update t dst (rep (bitsVal (t src))) :=
  run_unaryB h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10 t r c d e

theorem run_setU (t : Tape.Store 59) {N K : ℕ} (h1 : t 1 = pw N) (h2 : t 2 = pw K)
    (h12 : t 12 = bw (Nat.size N + 3) (2 * N)) (h7 : t 7 = []) (h8 : t 8 = []) (h9 : t 9 = [])
    (h30 : t 30 = []) (h31 : t 31 = []) (h32 : t 32 = []) :
    run setU t = Function.update (Function.update (Function.update t 30 (rep K)) 31 (rep N)) 32
      (rep (2 * N)) := by
  have hQ' : 2 * N < 2 ^ (Nat.size N + 3) := lt_of_lt_of_le (two_mul_lt_size N)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  simp only [setU, seqs, run_seq]
  have r1 := run_unaryB' t (src := 2) (dst := 30) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h7 h8 h30 h9
  set t1 := Function.update t 30 (rep (bitsVal (t 2)))
  have r2 := run_unaryB' t1 (src := 1) (dst := 31) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [t1, h7]) (by simp [t1, h8]) (by simp [t1, h31])
    (by simp [t1, h9])
  set t2 := Function.update t1 31 (rep (bitsVal (t1 1)))
  have r3 := run_unaryB' t2 (src := 12) (dst := 32) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [t2, t1, h7]) (by simp [t2, t1, h8])
    (by simp [t2, t1, h32]) (by simp [t2, t1, h9])
  rw [r1, r2, r3]
  simp [t2, t1, h1, h2, h12, bitsVal_pw, bitsVal_bw hQ']

theorem run_setD (t : Tape.Store 59) (h7 : t 7 = []) (h8 : t 8 = []) (h9 : t 9 = [])
    (h36 : t 36 = []) :
    run setD t = Function.update t 36 (rep (bitsVal (t 16))) :=
  run_unaryB' t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h7 h8 h36 h9

theorem run_setZ (t : Tape.Store 59) {N K : ℕ} {X : List Bool} (h6 : t 6 = X)
    (h30 : t 30 = rep K) (h31 : t 31 = rep N) (h37 : t 37 = []) (h57 : t 57 = [])
    (h58 : t 58 = []) :
    run setZ t = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update t 37 (rep (N * K) false)) 41 (rep (N * K) false)) 42
        (rep (N * K) false)) 39 (rep (N * K) false)) 40 X) 44 (rep X.length false) := by
  simp only [setZ, crep, seqs, run_seq, run_copy]
  rw [run_rep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) false _
    (by simp [h57])]
  simp only [run_copy, run_setZero]
  simp [h6, h30, h31, h37, h58]
  funext i; simp only [Function.update_apply]; split_ifs <;> simp_all

theorem run_setM (t : Tape.Store 59) {N K : ℕ} (hN : 1 ≤ N) (h37 : t 37 = rep (N * K) false)
    (h30 : t 30 = rep K) :
    run setM t = Function.update t 38 (rep K ++ rep (N * K - K) false) := by
  have hK : K ≤ N * K := Nat.le_mul_of_pos_left K hN
  simp only [setM, run_seq, run_copy, run_prim, Prim.apply, Function.update_self]
  rw [show (Function.update t 38 (t 37)) 30 = rep K by simp [h30], h37, carryOp_orA_rep,
    Nat.min_eq_left hK]
  simp

theorem run_setK (t : Tape.Store 59) {K : ℕ} (h30 : t 30 = rep K) :
    run setK t = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update t 55 (lowM K)) 54 (topM K)) 56 (oneM K)) 51 (wide K 0)) 52
        (wide K 0)) 53 (wide K 0) := by
  simp only [setK, seqs, run_seq, run_copy, run_setZero, run_prim, Prim.apply, run_tail]
  simp [h30, lowM, topM, oneM, wide_zero, List.replicate_succ]

end AutTM

end SigabaNeo.Circuit.RingOps
