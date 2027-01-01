import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Entry

/-!
# The check pass: semantics of a row

* `run_forP_G`: the counter idiom `forP c t body` (`|s t| - 1` rounds) on a family of stores.
* `run_row`: a row of the negacyclic matrix, held in the row buffer (tape `19`): its first register
  is shifted into `A` (tape `6`), its entries are checked (`rowM`), and the buffer becomes the next
  row (`negrot`).
-/

namespace SigabaNeo.ComponentMachines.RingParser

namespace Pass2

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words
open scoped Prog

/-- **The shortened counter idiom on a family of stores.** -/
theorem run_forP_G (c t : Fin 35) (body : Prog 35) (G : ℕ → Store 35) (s : Store 35)
    (hs : Function.update s c (s t).tail = Function.update (G 0) c (s t).tail)
    (hstep : ∀ j < (s t).tail.length, ∀ w, run body (Function.update (G j) c w) =
      Function.update (G (j + 1)) c w) :
    run (forP c t body) s = Function.update (G (s t).tail.length) c [] := by
  rw [forP, run_seq, run_seq, run_copy, run_tail, Function.update_self, Function.update_idem, hs,
    run_loop_roundStep, Function.update_self, iter_famG c body G (s t).tail hstep _ le_rfl,
    List.drop_length]

/-- The constant tapes and the blank registers of the pass, for a cursor of `n` cells. -/
structure Ctx (n : ℕ) (s : Store 35) : Prop where
  h11 : s 11 = ones (s 3).length
  h12 : s 12 = ones n
  h13 : s 13 = ones 2
  h14 : s 14 = ones 4
  h15 : s 15 = ones 8
  h16 : s 16 = ones 16
  h17 : s 17 = [true]
  h18 : s 18 = [false]
  b21 : s 21 = []
  b22 : s 22 = []
  b23 : s 23 = []
  b24 : s 24 = []
  b25 : s 25 = []
  b26 : s 26 = []
  b27 : s 27 = []
  b28 : s 28 = []
  b29 : s 29 = []

theorem Ctx.upd {n : ℕ} {s : Store 35} (h : Ctx n s) {t : Fin 35} (h3 : t ≠ 3)
    (ht : t.val < 11 ∨ t.val = 19 ∨ t.val = 20 ∨ 29 < t.val) (v : List Bool) : Ctx n (Function.update s t v) := by
  have hne : ∀ u : Fin 35, (u = 3 ∨ (11 ≤ u.val ∧ u.val ≤ 18) ∨ (21 ≤ u.val ∧ u.val ≤ 29)) → Function.update s t v u = s u := by
    intro u hu
    apply Function.update_of_ne
    rintro rfl
    rcases hu with rfl | hu
    · exact h3 rfl
    · omega
  exact ⟨by rw [hne 11 (by decide), hne 3 (by decide), h.h11], by rw [hne 12 (by decide), h.h12],
    by rw [hne 13 (by decide), h.h13], by rw [hne 14 (by decide), h.h14],
    by rw [hne 15 (by decide), h.h15], by rw [hne 16 (by decide), h.h16],
    by rw [hne 17 (by decide), h.h17], by rw [hne 18 (by decide), h.h18],
    by rw [hne 21 (by decide), h.b21], by rw [hne 22 (by decide), h.b22],
    by rw [hne 23 (by decide), h.b23], by rw [hne 24 (by decide), h.b24],
    by rw [hne 25 (by decide), h.b25], by rw [hne 26 (by decide), h.b26],
    by rw [hne 27 (by decide), h.b27], by rw [hne 28 (by decide), h.b28],
    by rw [hne 29 (by decide), h.b29]⟩

/-- The rotation of a flattened row by all its registers but the last. -/
theorem rotate_flatten_last {K : ℕ} (row : List (List Bool)) (hreg : Regs K row) (hN : row ≠ []) :
    row.flatten.rotate ((row.length - 1) * K) =
      row.getLast hN ++ row.dropLast.flatten := by
  have hsplit := (negrot_split row hN).1
  have hl : row.dropLast.flatten.length = (row.length - 1) * K := by
    rw [length_flatten_regs (fun r hr => hreg r (List.dropLast_subset _ hr)),
      List.length_dropLast]
  rw [← hl]
  conv_lhs => arg 1; rw [hsplit]
  rw [List.flatten_append, List.flatten_singleton, List.rotate_append_length_eq]

/-- **A row** of the matrix. -/
theorem run_row (n : ℕ) (s : Store 35) (e : ES) (rr : List (List Bool))
    (hreg : Regs (s 3).length rr) (hlen : rr.length = (s 2).length) (hN : rr ≠ [])
    (hc : Ctx n s) (h32 : s 32 = []) (h33 : s 33 = []) (h19 : s 19 = rr.flatten)
    (h20 : s 20 = ones (s 3).length ++ List.replicate ((rr.length - 1) * (s 3).length) false) :
    run row (setES s e) =
      setES (Function.update (Function.update s 6 (qd (s 6) (rr.headD []))) 19
        (negrot rr).flatten) (rowM n rr e) := by
  obtain ⟨x, rs, rfl⟩ : ∃ x rs, rr = x :: rs := List.exists_cons_of_ne_nil hN
  have hx : x.length = (s 3).length := hreg x (by simp)
  simp only [row, run_seq]
  rw [run_takeW (by decide), setES_of_ne _ _ (by decide) (by decide),
    setES_of_ne _ _ (by decide) (by decide), hc.h11, h19, length_ones, ← hx,
    takeD_flatten_cons x rs rfl, update_setES _ _ (by decide) (by decide)]
  rw [run_outW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [setES, h32]) (by simp [setES, hx])]
  simp (config := {decide := true}) only [setES_of_ne, update_setES, Function.update_apply,
    ↓reduceIte]
  have hS : Function.update (Function.update (Function.update s 29 x) 6 (qd (s 6) x)) 29 [] =
      Function.update s 6 (qd (s 6) x) := by
    funext t; simp only [Function.update_apply]; split_ifs <;> simp_all [hc.b29]
  rw [hS]
  set s1 := Function.update s 6 (qd (s 6) x) with hs1
  have hc1 : Ctx n s1 := hc.upd (by decide) (by decide) _
  have h1_2 : s1 2 = s 2 := by simp [hs1]
  have h1_3 : s1 3 = s 3 := by simp [hs1]
  have h1_19 : s1 19 = (x :: rs).flatten := by simp [hs1, h19]
  have h1_32 : s1 32 = [] := by simp [hs1, h32]
  have h1_33 : s1 33 = [] := by simp [hs1, h33]
  -- the entries
  rw [run_forN_G 32 2 entry (fun j => setES (Function.update s1 19
      (((x :: rs).drop j ++ (x :: rs).take j).flatten))
      (((x :: rs).take j).foldl (fun e y => entM n y e) e)) _
    (by
      funext t; simp only [List.drop_zero, List.take_zero, List.append_nil, List.foldl_nil, ← h1_19,
        Function.update_eq_self])
    (fun j hj w => by
      have hj' : j < (x :: rs).length := by rw [hlen]; simpa [setES_of_ne, h1_2] using hj
      obtain ⟨hd1, ht1⟩ := drop_take_succ (x :: rs) j hj'
      rw [update_setES _ _ (by decide) (by decide), run_entry n _ _ ((x :: rs)[j])
        ((x :: rs).drop (j + 1) ++ (x :: rs).take j)
        (by simp [hd1]) (by simp [h1_3]; exact hreg _ (List.getElem_mem hj'))
        (by simp [hc1.h11, h1_3]) (by simp [hc1.b21]) (by simp [hc1.b22]) (by simp [hc1.b23])
        (by simp [hc1.b24]) (by simp [hc1.b25]) (by simp [hc1.b26]) (by simp [hc1.b27])
        (by simp [hc1.b28]) (by simp [h1_33]) (by simp [hc1.h15]) (by simp [hc1.h16])
        (by simp [hc1.h17]) (by simp [hc1.h18]) (by simp [hc1.h12])]
      rw [update_setES _ _ (by decide) (by decide), ht1, List.foldl_append]
      congr 1
      funext t; simp only [Function.update_apply]; split_ifs <;> simp_all)]
  rw [setES_of_ne _ _ (by decide) (by decide), h1_2, ← hlen, List.drop_length, List.take_length,
    List.nil_append]
  conv => enter [1, 2, 2, 2, 2, 1, 1]; rw [← h1_19, Function.update_eq_self]
  rw [update_setES _ _ (by decide) (by decide)]
  conv => enter [1, 2, 2, 2, 2, 1]; rw [← h1_32, Function.update_eq_self]
  rw [run_chunk (by decide) n _ true false _ hc1.b25 hc1.b26 hc1.b27 hc1.b28 hc1.h14 hc1.h12
    hc1.h17 hc1.h18]
  set e1 := chk n 2 true false ((x :: rs).foldl (fun e y => entM n y e) e) with he1
  have hK : (s1 3).length = (s 3).length := by rw [h1_3]
  -- rotate by all registers but the last
  rw [run_forP_G 32 2 (rotW 33 3 19) (fun j => setES (Function.update s1 19
      ((x :: rs).flatten.rotate (j * (s 3).length))) e1) _
    (by
      funext t; simp only [zero_mul, List.rotate_zero, ← h1_19, Function.update_eq_self])
    (fun j hj w => by
      rw [update_setES _ _ (by decide) (by decide), run_rotW (by decide) (by decide) (by decide) _
        (by simp [setES, h1_33]), setES_of_ne _ _ (by decide) (by decide),
        setES_of_ne _ _ (by decide) (by decide), update_setES _ _ (by decide) (by decide)]
      rw [update_setES _ _ (by decide) (by decide)]
      congr 1
      funext t
      by_cases ht19 : t = 19
      · subst ht19; simp [h1_3, List.rotate_rotate, add_mul]
      · by_cases ht32 : t = 32
        · subst ht32; simp
        · simp [ht19, ht32])]
  rw [setES_of_ne _ _ (by decide) (by decide), h1_2, List.length_tail, ← hlen,
    rotate_flatten_last _ hreg hN, update_setES _ _ (by decide) (by decide),
    Function.update_comm (show (19 : Fin 35) ≠ 32 by decide),
    show Function.update s1 32 [] = s1 from Function.update_eq_self_iff.mpr h1_32.symm]
  set y := (x :: rs).getLast hN with hy
  set r := (x :: rs).dropLast.flatten with hr
  have hyl : y.length = (s 3).length := hreg y (List.getLast_mem hN)
  have hrl : r.length = ((x :: rs).length - 1) * (s 3).length := by
    rw [hr, length_flatten_regs (fun r hr => hreg r (List.dropLast_subset _ hr)),
      List.length_dropLast]
  have hmask : s1 20 = ones y.length ++ List.replicate r.length false := by
    rw [hyl, hrl, hs1, Function.update_of_ne (by decide), h20]
  simp (config := {decide := true}) only [car, run_prim, Prim.apply, setES_of_ne,
    Function.update_self]
  rw [Function.update_of_ne (by decide), hmask, carryOp_xorOp_mask,
    update_setES _ _ (by decide) (by decide), Function.update_idem]
  have hc2 : Ctx n (Function.update s1 19 (y.map not ++ r)) := hc1.upd (by decide) (by decide) _
  rw [run_redFirst _ e1 (y.map not) r (by simp) (by simp [hyl, h1_3]) (by simp [hc1.h11])
    (by simp [hmask, hyl, h1_3]) hc2.b21 hc2.b27, Function.update_idem]
  congr 1

end Pass2

end SigabaNeo.ComponentMachines.RingParser
