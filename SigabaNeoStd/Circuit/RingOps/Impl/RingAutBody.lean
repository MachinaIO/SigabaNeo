import SigabaNeoStd.Circuit.RingOps.Impl.RingAutSetup

/-!
# `Aut` on column primitives: one element

The run of `body` on one element (`run_body`): Horner's rule over the coefficients (`run_hStepP`,
`run_horner`), the final multiplications by `X^{−d}` (`run_post`), the canonical pass and the swap
into the queue.
-/

namespace SigabaNeo.Circuit.RingOps

namespace AutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.Automorphism

theorem zipWith_mask {K m : ℕ} {l : List Bool} (hl : l.length = K + m) :
    List.zipWith (· && ·) l (rep K ++ rep m false) = maskW K l := by
  have h1 : (l.take K).length = K := by simp; omega
  have h2 : (l.drop K).length = m := by simp; omega
  conv_lhs => rw [← List.take_append_drop K l]
  rw [List.zipWith_append (by simp [h1]), zipWith_and_replicate_true _ _ h1,
    zipWith_and_replicate_false _ _ h2, maskW, hl, Nat.add_sub_cancel_left]

/-- One Horner round. -/
theorem run_hStepP (t : Tape.Store 59) {N K d : ℕ} {e xe : List Bool} (hN : 0 < N)
    (h30 : t 30 = rep K) (h31 : t 31 = rep N) (h32 : t 32 = rep (2 * N)) (h36 : t 36 = rep d)
    (hd : d ≤ 2 * N) (h38 : t 38 = rep K ++ rep (N * K - K) false)
    (h39 : t 39 = rep (N * K) false) (h41 : t 41 = xe) (hxe : xe.length = N * K) (h42 : t 42 = e)
    (he : e.length = N * K) (h43 : t 43 = []) (h45 : t 45 = []) (h47 : t 47 = [])
    (h48 : t 48 = []) (h49 : t 49 = []) (h50 : t 50 = []) (h51 : t 51 = wide K 0)
    (h52 : t 52 = wide K 0) (h53 : t 53 = wide K 0) (h54 : t 54 = topM K) (h55 : t 55 = lowM K) :
    run hStepP t = Function.update (Function.update t 42
      ((rotW K)^[d] (addW N K e (maskW K xe)))) 41 (rot K xe) := by
  have hKN : K ≤ N * K := Nat.le_mul_of_pos_left K hN
  -- the masked coefficient
  set t1 := Function.update t 43 (maskW K xe) with ht1
  have r1 : run (seq (.prim (.copy 43 41)) (.prim (.carry andOp 43 38))) t = t1 := by
    simp only [run_seq, run_prim, Prim.apply, Function.update_self, Function.update_idem]
    rw [show (Function.update t 43 (t 41)) 38 = t 38 by simp, h41, h38,
      carryOp_andOp _ _ (by simp [hxe]; omega), zipWith_mask (by omega)]
  -- the blockwise sum
  have r2 : run (elemLoop 48 31 49 30 42 43 51 52 53 50 (maddB 51 52 53 54 55)) t1 =
      Function.update t1 42 (addW N K e (maskW K xe)) := by
    have := run_elemLoop (Ce := 48) (U := 31) (Cw := 49) (W := 30) (Q := 42) (S := 43) (P := 51)
      (B := 52) (D := 53) (f := 50) (op := maddB 51 52 53 54 55) (by decide) hN
      (F := fun v b => mfold K (v + b)) (dv := fun v b => wide K ((v + b) / 2 ^ K))
      (fun v b hv hb => mfold_lt (by have := two_pow_succ_eq K; omega))
      (fun v b => length_wide K _) t1
      (fun t' v b hv hb hfix hP hB =>
        run_maddB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv hb
          t' hP hB
          ((hfix 54 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            (by simp [t1, h54]))
          ((hfix 55 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            (by simp [t1, h55])))
      (by simp [t1, h48]) (by simp [t1, h49]) (by simp [t1, h50]) (by simp [t1, h30])
      (by simp [t1, h31]) (by simp [t1, h42, he]) (by simp [t1, length_maskW (hxe ▸ hKN), hxe])
      (by simp [t1, h51]) (by simp [t1, h52]) (by simp [t1, h53])
    rw [this]
    simp [t1, h42, addW]
  set t2 := Function.update (Function.update t 42 (addW N K e (maskW K xe))) 41 (rot K xe) with ht2
  have r3 : run (seq (.prim (.clear 43)) (rotB 49 30 41)) (Function.update t1 42 (addW N K e (maskW K xe))) = t2 := by
    simp only [run_seq, run_clear]
    rw [run_rotB (by decide) _ (by simp [t1, h49]) (by simp [t1, h30, h41, hxe, hKN])]
    simp only [t2, t1]
    rw [show (Function.update (Function.update (Function.update t 43 (maskW K xe)) 42
      (addW N K e (maskW K xe))) 43 []) 30 = rep K by simp [h30],
      show (Function.update (Function.update (Function.update t 43 (maskW K xe)) 42
      (addW N K e (maskW K xe))) 43 []) 41 = xe by simp [h41], List.length_replicate]
    funext i; simp only [Function.update_apply]; split_ifs <;> simp_all
  have r4 := run_rotD (C := (49 : Fin 59)) (W := 30) (V := 32) (Dc := 45) (D := 36) (x := 42)
    (Zd := 39) (Cr := 47) (by decide) t2 (by simp [t2, h49]) (by simp [t2, h47]) (d := d)
    (z := N * K) (by simp [t2, h36]) (by simp [t2, h32]; exact hd) (by simp [t2, h39])
    (by simp [t2, h30, hKN]) (by simp [t2, h30, length_addW, hKN])
  have hrun : run hStepP t = run rotE (run (seq (.prim (.clear 43)) (rotB 49 30 41))
      (run (elemLoop 48 31 49 30 42 43 51 52 53 50 (maddB 51 52 53 54 55))
        (run (seq (.prim (.copy 43 41)) (.prim (.carry andOp 43 38))) t))) := rfl
  rw [hrun, r1, r2, r3, r4]
  simp only [t2]
  rw [show (Function.update (Function.update t 42 (addW N K e (maskW K xe))) 41 (rot K xe)) 30 =
    rep K by simp [h30], show (Function.update (Function.update t 42 (addW N K e (maskW K xe))) 41
      (rot K xe)) 42 = addW N K e (maskW K xe) by simp, List.length_replicate]
  funext i; simp only [Function.update_apply]; split_ifs <;> simp_all


/-- The Horner loop. -/
theorem run_horner (t : Tape.Store 59) {N K d : ℕ} {a : List Bool} (hN : 0 < N)
    (h30 : t 30 = rep K) (h31 : t 31 = rep N) (h32 : t 32 = rep (2 * N)) (h36 : t 36 = rep d)
    (hd : d ≤ 2 * N) (h38 : t 38 = rep K ++ rep (N * K - K) false)
    (h39 : t 39 = rep (N * K) false) (h41 : t 41 = a) (ha : a.length = N * K)
    (h42 : t 42 = rep (N * K) false) (h43 : t 43 = []) (h45 : t 45 = []) (h46 : t 46 = [])
    (h47 : t 47 = []) (h48 : t 48 = []) (h49 : t 49 = []) (h50 : t 50 = [])
    (h51 : t 51 = wide K 0) (h52 : t 52 = wide K 0) (h53 : t 53 = wide K 0)
    (h54 : t 54 = topM K) (h55 : t 55 = lowM K) :
    run (cloop 46 31 hStepP) t = Function.update t 42 (hW N K d a N) := by
  let G : ℕ → Tape.Store 59 := fun j =>
    Function.update (Function.update t 42 (hW N K d a j)) 41 (rot (j * K) a)
  have hlen := length_hW (K := K) hN d a
  have r := run_cloop 46 31 hStepP G t
    (by funext i; simp only [G, Function.update_apply]; split_ifs <;> simp_all [hW, rot_zero])
    (by simp [G, h31, h46]) (fun j hj w => by
      rw [h31, List.length_replicate] at hj
      have hjK : j * K + K ≤ N * K := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right K hj
      rw [run_hStepP (Function.update (G j) 46 w) (d := d) (e := hW N K d a j)
        (xe := rot (j * K) a) hN
        (by simp [G, h30]) (by simp [G, h31]) (by simp [G, h32]) (by simp [G, h36]) hd
        (by simp [G, h38]) (by simp [G, h39]) (by simp [G]) (length_rot_mul ha (by omega))
        (by simp [G]) (hlen j) (by simp [G, h43]) (by simp [G, h45]) (by simp [G, h47])
        (by simp [G, h48]) (by simp [G, h49]) (by simp [G, h50]) (by simp [G, h51])
        (by simp [G, h52]) (by simp [G, h53]) (by simp [G, h54]) (by simp [G, h55]),
        rot_rot (by rw [ha]; exact hjK), ← Nat.succ_mul]
      have e : (rotW K)^[d] (addW N K (hW N K d a j) (maskW K (rot (j * K) a))) =
        hW N K d a (j + 1) := rfl
      rw [e]
      funext i; simp only [G, Function.update_apply]; split_ifs <;> simp_all)
  rw [r, h31, List.length_replicate]
  have e : rot (N * K) a = a := by rw [← ha]; exact rot_length a
  funext i; simp only [G, Function.update_apply, e]; split_ifs <;> simp_all

theorem length_iter_rotW {N K : ℕ} (hN : 0 < N) (d j : ℕ) {l : List Bool} (hl : l.length = N * K) :
    (((rotW K)^[d])^[j] l).length = N * K := by
  rw [← Function.iterate_mul]; exact (rotW_iter hN _ hl).1

/-- The final rotations. -/
theorem run_post (t : Tape.Store 59) {N K d : ℕ} {h : List Bool} (hN : 0 < N)
    (h30 : t 30 = rep K) (h31 : t 31 = rep N) (h32 : t 32 = rep (2 * N)) (h36 : t 36 = rep d)
    (hd : d ≤ 2 * N) (h39 : t 39 = rep (N * K) false) (h42 : t 42 = h) (hh : h.length = N * K)
    (h45 : t 45 = []) (h46 : t 46 = []) (h47 : t 47 = []) (h49 : t 49 = []) :
    run (cloop 46 31 rotE) t = Function.update t 42 (((rotW K)^[d])^[N] h) := by
  have hKN : K ≤ N * K := Nat.le_mul_of_pos_left K hN
  let G : ℕ → Tape.Store 59 := fun j => Function.update t 42 (((rotW K)^[d])^[j] h)
  have r := run_cloop 46 31 rotE G t
    (by funext i; simp only [G, Function.update_apply]; split_ifs <;> simp_all)
    (by simp [G, h31, h46]) (fun j hj w => by
      have r4 := run_rotD (C := (49 : Fin 59)) (W := 30) (V := 32) (Dc := 45) (D := 36)
        (x := 42) (Zd := 39) (Cr := 47) (by decide) (Function.update (G j) 46 w)
        (by simp [G, h49]) (by simp [G, h47]) (d := d) (z := N * K) (by simp [G, h36])
        (by simp [G, h32]; exact hd) (by simp [G, h39]) (by simp [G, h30, hKN])
        (by simp [G, h30, length_iter_rotW hN d j hh, hKN])
      rw [r4]
      have e : (Function.update (G j) 46 w) 42 = ((rotW K)^[d])^[j] h := by simp [G]
      have e2 : ((Function.update (G j) 46 w) 30).length = K := by simp [G, h30]
      rw [e, e2, ← Function.iterate_succ_apply' ((rotW K)^[d])]
      funext i; simp only [G, Function.update_apply]; split_ifs <;> simp_all)
  rw [r, h31, List.length_replicate]

/-- The canonical pass. -/
theorem run_canonPass (t : Tape.Store 59) {N K : ℕ} {v : List Bool} (hN : 0 < N)
    (h30 : t 30 = rep K) (h31 : t 31 = rep N) (h39 : t 39 = rep (N * K) false)
    (h42 : t 42 = v) (hv : v.length = N * K) (h48 : t 48 = []) (h49 : t 49 = [])
    (h50 : t 50 = []) (h51 : t 51 = wide K 0) (h52 : t 52 = wide K 0)
    (h53 : t 53 = wide K 0) (h56 : t 56 = oneM K) :
    run (elemLoop 48 31 49 30 42 39 51 52 53 50 (canonB 51 53 56)) t =
      Function.update t 42 (canonW N K v) := by
  have := run_elemLoop (Ce := (48 : Fin 59)) (U := 31) (Cw := 49) (W := 30) (Q := 42) (S := 39)
    (P := 51) (B := 52) (D := 53) (f := 50) (op := canonB 51 53 56) (by decide) hN
    (F := fun v _ => canonV K v) (dv := fun v _ => wide K (v + 1))
    (fun v b hv hb => by unfold canonV; split_ifs <;> omega)
    (fun v b => length_wide K _) t
    (fun t' v b hv hb hfix hP hB =>
      run_canonB (by decide) (by decide) (by decide) hv t' hP
        ((hfix 56 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h56))
    h48 h49 h50 (by simp [h30]) (by simp [h31]) (by simp [h42, hv]) (by simp [h39]) h51 h52 h53
  rw [this, h42]; rfl


/-- The store between element rounds: the setup results and the blank scratch tapes. -/
structure Inv (S : Tape.Store 59) (N K G d : ℕ) (E : List Bool) : Prop where
  hN : 0 < N
  hG : G < 2 * N
  hd : d = G ^ bitsVal E % (2 * N)
  h12 : S 12 = bw (Nat.size N + 3) (2 * N)
  h13 : S 13 = bw (Nat.size N + 3) 1
  h14 : S 14 = bw (Nat.size N + 3) G
  h15 : S 15 = E
  h16 : S 16 = bw (Nat.size N + 3) d
  h17 : S 17 = []
  h18 : S 18 = []
  h19 : S 19 = []
  h20 : S 20 = []
  h21 : S 21 = []
  h22 : S 22 = []
  h23 : S 23 = []
  h30 : S 30 = rep K
  h31 : S 31 = rep N
  h32 : S 32 = rep (2 * N)
  h36 : S 36 = rep d
  h37 : S 37 = rep (N * K) false
  h38 : S 38 = rep K ++ rep (N * K - K) false
  h39 : S 39 = rep (N * K) false
  h41 : S 41 = rep (N * K) false
  h42 : S 42 = rep (N * K) false
  h43 : S 43 = []
  h45 : S 45 = []
  h46 : S 46 = []
  h47 : S 47 = []
  h48 : S 48 = []
  h49 : S 49 = []
  h50 : S 50 = []
  h51 : S 51 = wide K 0
  h52 : S 52 = wide K 0
  h53 : S 53 = wide K 0
  h54 : S 54 = topM K
  h55 : S 55 = lowM K
  h56 : S 56 = oneM K

theorem Inv.update {S : Tape.Store 59} {N K G d : ℕ} {E : List Bool} (h : Inv S N K G d E)
    (i : Fin 59) (hi : i = 40 ∨ i = 44 ∨ i = 7 ∨ i = 6 ∨ i = 10 ∨ i = 11) (v : List Bool) :
    Inv (Function.update S i v) N K G d E := by
  obtain ⟨hN, hG, hd, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h30, h31, h32,
    h36, h37, h38, h39, h41, h42, h43, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55,
    h56⟩ := h
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨hN, hG, hd, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa,
    by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa,
    by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa,
    by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa⟩

/-- One element round: `body` moves the first element of `X` to the end of `Y`. -/
theorem run_body (S : Tape.Store 59) {N K G d : ℕ} {E xs y : List Bool} (h : Inv S N K G d E)
    (hxs : N * K ≤ xs.length) (hy : N * K ≤ y.length) (hy0 : y.take (N * K) = rep (N * K) false)
    (h40 : S 40 = xs) (h44 : S 44 = y) :
    run body S = Function.update (Function.update S 40 (rot (N * K) xs)) 44
      (y.drop (N * K) ++ canonW N K (autW N K d (xs.take (N * K)))) := by
  obtain ⟨hN, hG, hd, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h30, h31, h32,
    h36, h37, h38, h39, h41, h42, h43, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55,
    h56⟩ := h
  have hdQ : d ≤ 2 * N := by
    rw [hd]; exact (Nat.mod_lt _ (by omega)).le
  have hQ : 2 * N < 2 ^ (Nat.size N + 2) := by
    have := two_mul_lt_size N; rw [pow_succ] at this ⊢; omega
  -- the exponent
  have r1 : run expo S = S := by
    rw [run_expo S (w := Nat.size N + 2) hQ (by omega) hG h12 h13 h14 h15 h17 h18 h19 h20 h21 h22
      h23, ← hd, ← h16, Function.update_eq_self]
  set a := xs.take (N * K) with ha_def
  have ha : a.length = N * K := by simp [a]; omega
  -- the load
  set S1 := Function.update (Function.update S 41 a) 40 (rot (N * K) xs) with hS1
  have r2 : run (loadG 49 37 41 40) S = S1 := by
    rw [run_loadG (by decide) (by decide) (by decide) S h49 (by simp [h37, h41])
      (by simp [h37, h40, hxs])]
    simp [h37, h41, h40, S1, a]
  have r3 := run_horner S1 (d := d) (a := a) hN (by simp [S1, h30]) (by simp [S1, h31])
    (by simp [S1, h32]) (by simp [S1, h36]) hdQ (by simp [S1, h38]) (by simp [S1, h39])
    (by simp [S1]) ha (by simp [S1, h42]) (by simp [S1, h43]) (by simp [S1, h45])
    (by simp [S1, h46]) (by simp [S1, h47]) (by simp [S1, h48]) (by simp [S1, h49])
    (by simp [S1, h50]) (by simp [S1, h51]) (by simp [S1, h52]) (by simp [S1, h53])
    (by simp [S1, h54]) (by simp [S1, h55])
  have hlh := length_hW (K := K) hN d a N
  have r4 := run_post (Function.update S1 42 (hW N K d a N)) (d := d) (h := hW N K d a N) hN
    (by simp [S1, h30]) (by simp [S1, h31]) (by simp [S1, h32]) (by simp [S1, h36]) hdQ
    (by simp [S1, h39]) (by simp) hlh (by simp [S1, h45]) (by simp [S1, h46]) (by simp [S1, h47])
    (by simp [S1, h49])
  rw [Function.update_idem] at r4
  have hlA : (autW N K d a).length = N * K := length_autW hN d a
  have r5 := run_canonPass (Function.update S1 42 (autW N K d a)) (v := autW N K d a) hN
    (by simp [S1, h30]) (by simp [S1, h31]) (by simp [S1, h39]) (by simp) hlA
    (by simp [S1, h48]) (by simp [S1, h49]) (by simp [S1, h50]) (by simp [S1, h51])
    (by simp [S1, h52]) (by simp [S1, h53]) (by simp [S1, h56])
  rw [Function.update_idem] at r5
  set c := canonW N K (autW N K d a) with hc
  have hlc : c.length = N * K := length_canonW N K _
  have r6 : run (swapG 49 37 44 42 50) (Function.update S1 42 c) =
      Function.update (Function.update S1 42 (rep (N * K) false)) 44 (y.drop (N * K) ++ c) := by
    rw [run_swapG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
      (by simp [S1, h49]) (by simp [S1, h50]) (by simp [S1, h37, hlc])
      (by simp [S1, h37, h44, hy])]
    have e1 : (Function.update S1 42 c) 37 = rep (N * K) false := by simp [S1, h37]
    have e2 : (Function.update S1 42 c) 44 = y := by simp [S1, h44]
    rw [e1, e2, Function.update_self, List.length_replicate, ← hlc, List.drop_length,
      List.take_length, List.nil_append, hlc, hy0]
    funext i; simp only [Function.update_apply]; split_ifs <;> simp_all
  have hrun : run body S = run (.prim (.copy 41 37)) (run (swapG 49 37 44 42 50)
      (run (elemLoop 48 31 49 30 42 39 51 52 53 50 (canonB 51 53 56)) (run (cloop 46 31 rotE)
        (run (cloop 46 31 hStepP) (run (loadG 49 37 41 40) (run expo S)))))) := rfl
  have hautW : ((rotW K)^[d])^[N] (hW N K d a N) = autW N K d a := rfl
  rw [hrun, r1, r2, r3, r4, hautW, r5, r6, run_copy]
  funext i; simp only [S1, Function.update_apply]; split_ifs <;> simp_all

end AutTM

end SigabaNeo.Circuit.RingOps
