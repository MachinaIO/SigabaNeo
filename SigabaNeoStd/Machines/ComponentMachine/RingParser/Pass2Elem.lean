import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Row

/-!
# The check pass: semantics of a ring element

* `run_pushes`, `run_load`: the row buffer (tape `19`) receives the first `N K` bits of `R0`
  (tape `4`), which is rotated by as many bits.
* `run_reds`: every register of the buffer is reduced modulo `2^K - 1`.
* `run_rows`: the `N` rows of the negacyclic matrix.
* `run_elem`: a whole ring element.
-/

namespace SigabaNeo.ComponentMachines.RingParser

namespace Pass2

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words
open scoped Prog

theorem hd_rotate (l : List Bool) (j : ℕ) (hj : j < l.length) : hd (l.rotate j) = l[j] := by
  rw [List.rotate_eq_drop_append_take hj.le, List.drop_eq_getElem_cons hj]; rfl

/-- `|s u|` bits of `R0` into the row buffer, `R0` rotated by as many bits. -/
theorem run_pushes {c u : Fin 35} (hc4 : c ≠ 4) (hc19 : c ≠ 19) (s : Store 35) (hc : s c = [])
    (hu : (s u).length ≤ (s 4).length) :
    run (forN c u (push 19 4 ⨾ push 4 4)) s =
      Function.update (Function.update s 19 (qd (s 19) ((s 4).take (s u).length))) 4
        ((s 4).rotate (s u).length) := by
  rw [run_forN_G c u _ (fun j => Function.update (Function.update s 19
      (qd (s 19) ((s 4).take j))) 4 ((s 4).rotate j)) s (by simp [qd_nil])
    (fun j hj w => by
      have hj4 : j < (s 4).length := by omega
      have k1 := hd_rotate (s 4) j hj4
      have k2 : (s 4).take (j + 1) = (s 4).take j ++ [(s 4)[j]] :=
        (List.take_concat_get' (s 4) j hj4).symm
      rw [run_seq, run_push, run_push]
      funext t
      by_cases h19 : t = 19
      · subst h19
        simp (config := {decide := true}) only [Function.update_apply, hc19.symm, hc4.symm,
          ↓reduceIte]
        rw [k2, ← qd_append, qd_single, k1]
      · by_cases h4 : t = 4
        · subst h4
          simp (config := {decide := true}) only [Function.update_apply, hc19.symm, hc4.symm,
            ↓reduceIte]
          rw [tail_append_hd, List.rotate_rotate]
        · by_cases htc : t = c
          · subst htc; simp [h19, h4]
          · simp [Function.update_apply, h19, h4, htc])]
  funext t
  by_cases htc : t = c
  · subst htc; simp [hc4, hc19, hc]
  · simp [htc]

theorem take_rotate_of_le (l : List Bool) {a b : ℕ} (h : a + b ≤ l.length) :
    (l.rotate a).take b = (l.drop a).take b := by
  rw [List.rotate_eq_drop_append_take (by omega), List.take_append_of_le_length (by simp; omega)]

/-- **Load the row buffer**: `N K` bits of `R0` (`N = |s 2|`, `K = |s 3|`). -/
theorem run_load (s : Store 35) (h31 : s 31 = []) (h32 : s 32 = [])
    (hle : (s 2).length * (s 3).length ≤ (s 4).length) :
    run (forN 31 2 (forN 32 3 (push 19 4 ⨾ push 4 4))) s =
      Function.update (Function.update s 19
        (qd (s 19) ((s 4).take ((s 2).length * (s 3).length)))) 4
        ((s 4).rotate ((s 2).length * (s 3).length)) := by
  rw [run_forN_G 31 2 _ (fun j => Function.update (Function.update s 19
      (qd (s 19) ((s 4).take (j * (s 3).length)))) 4 ((s 4).rotate (j * (s 3).length))) s
      (by simp [qd_nil])
    (fun j hj w => by
      have hjK : j * (s 3).length + (s 3).length ≤ (s 4).length := by
        have := Nat.mul_le_mul_right (s 3).length (show j + 1 ≤ (s 2).length by omega)
        rw [Nat.succ_mul] at this; omega
      rw [run_pushes (by decide) (by decide) _ (by simp [h32]) (by simp; omega)]
      simp (config := {decide := true}) only [Function.update_apply, ↓reduceIte]
      rw [qd_append, take_rotate_of_le _ hjK, ← List.take_add, ← Nat.succ_mul,
        List.rotate_rotate, ← Nat.succ_mul]
      funext t
      by_cases h19 : t = 19
      · subst h19; simp
      · by_cases h4 : t = 4
        · subst h4; simp
        · by_cases h31 : t = 31
          · subst h31; simp
          · simp [h19, h4, h31])]
  funext t
  by_cases htc : t = 31
  · subst htc; simp [h31]
  · simp [htc]

/-- **Reduce the registers** of the row buffer. -/
theorem run_reds (n : ℕ) (s : Store 35) (e : ES) (r0 : List (List Bool))
    (hreg : Regs (s 3).length r0) (hlen : r0.length = (s 2).length) (hc : Ctx n s)
    (h19 : s 19 = r0.flatten)
    (h20 : s 20 = ones (s 3).length ++ List.replicate ((r0.length - 1) * (s 3).length) false)
    (h31 : s 31 = []) (h32 : s 32 = []) :
    run (forN 31 2 (redFirst ⨾ rotW 32 3 19)) (setES s e) =
      setES (Function.update s 19 (r0.map red).flatten) e := by
  rw [run_forN_G 31 2 _ (fun j => setES (Function.update s 19
      ((r0.drop j ++ (r0.take j).map red).flatten)) e) _
    (by simp only [List.drop_zero, List.take_zero, List.map_nil, List.append_nil, ← h19,
      Function.update_eq_self])
    (fun j hj w => by
      have hj' : j < r0.length := by rw [hlen]; simpa [setES_of_ne] using hj
      obtain ⟨hd1, ht1⟩ := drop_take_succ r0 j hj'
      have hy : r0[j].length = (s 3).length := hreg _ (List.getElem_mem hj')
      set R := (r0.drop (j + 1) ++ (r0.take j).map red).flatten with hR
      have hRreg : Regs (s 3).length (r0.drop (j + 1) ++ (r0.take j).map red) :=
        (hreg.drop _).append ((hreg.take _).map red (fun x hx => by rw [length_red, hx]))
      have hRl : R.length = (r0.length - 1) * (s 3).length := by
        rw [hR, length_flatten_regs hRreg]
        simp only [List.length_append, List.length_drop, List.length_map, List.length_take]
        congr 1; omega
      rw [run_seq, update_setES _ _ (by decide) (by decide),
        run_redFirst _ e (r0[j]) R (by rw [Function.update_of_ne (by decide), Function.update_self, hd1, List.cons_append,
            List.flatten_cons]) (by simp [hy])
          (by simp [hc.h11]) (by simp [h20, hRl]) (by simp [hc.b21]) (by simp [hc.b27])]
      rw [run_rotW (by decide) (by decide) (by decide) _ (by simp [setES, h32]),
        setES_of_ne _ _ (by decide) (by decide), setES_of_ne _ _ (by decide) (by decide),
        update_setES _ _ (by decide) (by decide), update_setES _ _ (by decide) (by decide)]
      congr 1
      have hrot : (red r0[j] ++ R).rotate (s 3).length =
          (r0.drop (j + 1) ++ (r0.take (j + 1)).map red).flatten := by
        rw [hR, ← List.flatten_cons, rotate_flatten_cons _ _ (by rw [length_red, hy]), ht1,
          List.map_append, List.append_assoc]
        rfl
      funext t
      by_cases h19 : t = 19
      · subst h19; simp [hrot]
      · by_cases h31 : t = 31
        · subst h31; simp
        · simp [h19, h31])]
  rw [setES_of_ne _ _ (by decide) (by decide), ← hlen, List.drop_length, List.take_length,
    List.nil_append, update_setES _ _ (by decide) (by decide),
    Function.update_comm (show (19 : Fin 35) ≠ 31 by decide),
    show Function.update s 31 [] = s from Function.update_eq_self_iff.mpr h31.symm]

/-- **The rows** of a ring element. -/
theorem run_rows (n : ℕ) (s : Store 35) (e : ES) (r : List (List Bool))
    (hreg : Regs (s 3).length r) (hlen : r.length = (s 2).length) (hN : 1 ≤ (s 2).length)
    (hc : Ctx n s) (h19 : s 19 = r.flatten)
    (h20 : s 20 = ones (s 3).length ++ List.replicate ((r.length - 1) * (s 3).length) false)
    (h31 : s 31 = []) (h32 : s 32 = []) (h33 : s 33 = []) :
    run (forN 31 2 row) (setES s e) =
      setES (Function.update (Function.update s 6
        (qd (s 6) (((rowsOf (s 2).length r).map (fun row => row.headD [])).flatten))) 19
        (negrot^[(s 2).length] r).flatten)
        ((rowsOf (s 2).length r).foldl (fun e row => rowM n row e) e) := by
  rw [run_forN_G 31 2 _ (fun j => setES (Function.update (Function.update s 6
      (qd (s 6) (((rowsOf j r).map (fun row => row.headD [])).flatten))) 19
      (negrot^[j] r).flatten) ((rowsOf j r).foldl (fun e row => rowM n row e) e)) _
    (by simp only [rowsOf, List.range_zero, List.map_nil, List.flatten_nil, qd_nil,
      Function.iterate_zero, id, List.foldl_nil, ← h19, Function.update_eq_self])
    (fun j hj w => by
      have hjl : (negrot^[j] r).length = r.length := negrot_iter_length rfl (by omega) j
      have hne : negrot^[j] r ≠ [] := by
        intro h; rw [h] at hjl; simp at hjl; omega
      set s' := Function.update (Function.update (Function.update s 6
        (qd (s 6) (((rowsOf j r).map (fun row => row.headD [])).flatten))) 19
        (negrot^[j] r).flatten) 31 w with hs'
      have hc' : Ctx n s' := ((hc.upd (by decide) (by decide) _).upd (by decide) (by decide) _).upd
        (by decide) (by decide) _
      rw [update_setES _ _ (by decide) (by decide), ← hs',
        run_row n s' _ (negrot^[j] r) (by simpa [hs'] using negrot_iter_regs hreg j)
          (by simp [hs', hjl, hlen]) hne hc' (by simp [hs', h32]) (by simp [hs', h33])
          (by simp [hs']) (by simp [hs', h20, hjl])]
      rw [update_setES _ _ (by decide) (by decide), rowsOf_succ, List.foldl_append,
        Function.iterate_succ_apply']
      congr 1
      funext t
      by_cases h6 : t = 6
      · subst h6; simp [hs', qd_append]
      · by_cases h19 : t = 19
        · subst h19; simp [hs']
        · by_cases h31 : t = 31
          · subst h31; simp [hs']
          · simp [hs', h6, h19, h31])]
  rw [setES_of_ne _ _ (by decide) (by decide), update_setES _ _ (by decide) (by decide)]
  congr 1
  funext t
  by_cases h31' : t = 31
  · subst h31'; simp [h31]
  · simp [h31']

/-- **A ring element**: its row `0` is at the front of `R0`. -/
theorem run_elem (n : ℕ) (s : Store 35) (e : ES) (r0 : List (List Bool)) (rest : List Bool)
    (hreg : Regs (s 3).length r0) (hlen : r0.length = (s 2).length) (hN : 1 ≤ (s 2).length)
    (hc : Ctx n s) (h4 : s 4 = r0.flatten ++ rest)
    (h34 : (s 34).length = (s 2).length * (s 3).length) (h19 : s 19 = []) (h20 : s 20 = [])
    (h31 : s 31 = []) (h32 : s 32 = []) (h33 : s 33 = []) :
    run elem (setES s e) =
      setES (Function.update (Function.update s 4 (rest ++ r0.flatten)) 6
        (qd (s 6) (((rowsOf (s 2).length (r0.map red)).map (fun row => row.headD [])).flatten)))
        (blkM n (s 2).length r0 e) := by
  have hF : r0.flatten.length = (s 2).length * (s 3).length := by
    rw [length_flatten_regs hreg, hlen]
  simp only [elem, run_seq]
  rw [run_copy (19 : Fin 35) 34, setES_of_ne _ _ (by decide) (by decide),
    update_setES _ _ (by decide) (by decide), run_load _ (by simp [setES, h31]) (by simp [setES, h32])
      (by simp (config := {decide := true}) only [setES_of_ne, Function.update_apply,
            ↓reduceIte, h4]; rw [List.length_append, hF]; omega)]
  simp (config := {decide := true}) only [setES_of_ne, Function.update_apply, ↓reduceIte, h4]
  rw [qd_of_length (by rw [h34, List.length_take, List.length_append, hF]; omega), List.take_left' hF, ← hF, List.rotate_append_length_eq,
    update_setES _ _ (by decide) (by decide), update_setES _ _ (by decide) (by decide),
    Function.update_idem]
  have hmask : takeD r0.flatten.length (ones (s 3).length) =
      ones (s 3).length ++ List.replicate (((r0.map red).length - 1) * (s 3).length) false := by
    rw [takeD_of_le (by rw [hF, length_ones]; exact Nat.le_mul_of_pos_left _ hN), length_ones, hF,
      List.length_map, hlen, Nat.sub_mul, one_mul]
  simp (config := {decide := true}) only [car, run_prim, Prim.apply, setES_of_ne,
    update_setES, Function.update_apply, ↓reduceIte, carryOp_takeOp', hc.h11]
  rw [hmask]
  set s2 := Function.update (Function.update (Function.update s 19 r0.flatten) 4
    (rest ++ r0.flatten)) 20 (ones (s 3).length ++
      List.replicate (((r0.map red).length - 1) * (s 3).length) false) with hs2
  have hc2 : Ctx n s2 := ((hc.upd (by decide) (by decide) _).upd (by decide) (by decide) _).upd
    (by decide) (by decide) _
  rw [Function.update_idem, ← hs2, run_reds n s2 e r0 (by simpa [hs2] using hreg)
    (by simp [hs2, hlen]) hc2 (by simp [hs2]) (by simp [hs2]) (by simp [hs2, h31])
    (by simp [hs2, h32])]
  rw [run_rows n _ e (r0.map red) (by simpa [hs2] using hreg.map red (fun x hx => by
      rw [length_red, hx])) (by simp [hs2, hlen]) (by simpa [hs2] using hN)
    (hc2.upd (by decide) (by decide) _) (by simp [hs2]) (by simp [hs2]) (by simp [hs2, h31])
    (by simp [hs2, h32]) (by simp [hs2, h33])]
  simp (config := {decide := true}) only [update_setES]
  congr 1
  funext t
  simp (config := {decide := true}) only [hs2, Function.update_apply, ↓reduceIte]
  by_cases h20' : t = 20
  · subst h20'; simp [h20]
  by_cases h19' : t = 19
  · subst h19'; simp [h19]
  by_cases h6 : t = 6
  · subst h6; simp
  by_cases h4' : t = 4
  · subst h4'; simp
  simp [h20', h19', h6, h4']

end Pass2

end SigabaNeo.ComponentMachines.RingParser
