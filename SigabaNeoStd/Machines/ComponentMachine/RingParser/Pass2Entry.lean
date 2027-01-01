import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Chunk

/-!
# The check pass: semantics of a register's chunks, of an entry and of `redFirst`

* `run_bitB`, `run_bits`: the chunks `1^(2L-1) b` of the bits of a register `x`, present while
  `sufOr x` holds (`K` rounds, `x` and `sufOr x` consumed from tapes `21`, `22`).
* `run_entry`: an entry of the row buffer (tape `19`): `entM`, then the buffer is rotated by one
  register.
* `run_redFirst`: the first register of the buffer is reduced modulo `2^K - 1`.
-/

namespace SigabaNeo.ComponentMachines.RingParser

namespace Pass2

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words
open scoped Prog

theorem setES_ext {s s' : Store 35} (h : ∀ t, t ≠ 9 → t ≠ 10 → s t = s' t) (e : ES) :
    setES s e = setES s' e := by
  funext t
  by_cases h9 : t = 9
  · subst h9; simp
  · by_cases h10 : t = 10
    · subst h10; simp
    · rw [setES_of_ne _ _ h9 h10, setES_of_ne _ _ h9 h10, h t h9 h10]

/-- One bit of a register. -/
theorem run_bitB {O : Fin 35} {L : ℕ} (hm : (O, L) = (16, 8) ∨ (O, L) = (14, 2)) (n : ℕ)
    (s : Store 35) (e : ES) (x g : Bool) (xs gs : List Bool) (h21 : s 21 = x :: xs)
    (h22 : s 22 = g :: gs) (h23 : s 23 = []) (h24 : s 24 = []) (h25 : s 25 = []) (h26 : s 26 = [])
    (h27 : s 27 = []) (h28 : s 28 = []) (hO : s O = ones (2 * L)) (h12 : s 12 = ones n) :
    run (bitB O L) (setES s e) =
      setES (Function.update (Function.update s 21 xs) 22 gs) (chk n L g x e) := by
  simp only [Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp (config := {decide := true}) only [bitB, run_seq, run_pop, update_setES,
      setES_of_ne, Function.update_apply, h21, h22, List.tail_cons, List.take_succ_cons,
      List.take_zero]
    rw [run_chunk (by decide) n _ g x e (by simp [h25]) (by simp [h26]) (by simp [h27])
      (by simp [h28]) (by simp [hO]) (by simp [h12]) (by simp) (by simp)]
    simp (config := {decide := true}) only [run_clear, update_setES]
    refine setES_ext (fun t _ _ => ?_) _
    simp only [Function.update_apply]
    split_ifs <;> simp_all

/-- The fold over the first `j + 1` pairs. -/
theorem foldl_zip_succ {α : Type} (F : α → Bool × Bool → α) (a b : List Bool) (hab : a.length = b.length)
    (j : ℕ) (hj : j < b.length) (e : α) :
    ((List.zip a b).take (j + 1)).foldl F e =
      F (((List.zip a b).take j).foldl F e) (a[j]'(by omega), b[j]) := by
  have hz : j < (List.zip a b).length := by simp [List.length_zip]; omega
  rw [← List.take_concat_get' _ _ hz, List.foldl_append]
  simp [List.getElem_zip]

/-- **The chunks of a register**: `K` rounds of `bitB`. -/
theorem run_bits {c O : Fin 35} {L : ℕ} (hm : (c, O, L) = (33, 16, 8) ∨ (c, O, L) = (32, 14, 2))
    (n : ℕ) (s : Store 35) (e : ES) (x : List Bool) (hK : (s 3).length = x.length)
    (h21 : s 21 = x) (h22 : s 22 = sufOr x) (h23 : s 23 = []) (h24 : s 24 = []) (h25 : s 25 = [])
    (h26 : s 26 = []) (h27 : s 27 = []) (h28 : s 28 = []) (hc : s c = [])
    (hO : s O = ones (2 * L)) (h12 : s 12 = ones n) :
    run (forN c 3 (bitB O L)) (setES s e) =
      setES (Function.update (Function.update s 21 []) 22 [])
        ((List.zip (sufOr x) x).foldl (fun e p => chk n L p.1 p.2 e) e) := by
  have hlen : (sufOr x).length = x.length := length_sufOr x
  simp only [Prod.mk.injEq] at hm
  have hOL : (O, L) = (16, 8) ∨ (O, L) = (14, 2) := by
    rcases hm with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp
  have hc9 : c ≠ 9 := by rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hc10 : c ≠ 10 := by rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hcs : ∀ t ∈ [3, 12, 21, 22, 23, 24, 25, 26, 27, 28, O], c ≠ t := by
    rcases hm with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcs
  obtain ⟨hc3, hc12, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hcO⟩ := hcs
  have hO21 : O ≠ 21 ∧ O ≠ 22 ∧ O ≠ 23 ∧ O ≠ 24 ∧ O ≠ 12 := by
    rcases hOL with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, -⟩ := h <;> decide
  let G : ℕ → Store 35 := fun j => setES (Function.update (Function.update s 21 (x.drop j)) 22
    ((sufOr x).drop j)) (((List.zip (sufOr x) x).take j).foldl (fun e p => chk n L p.1 p.2 e) e)
  have hfin : G x.length = setES (Function.update (Function.update s 21 []) 22 [])
      ((List.zip (sufOr x) x).foldl (fun e p => chk n L p.1 p.2 e) e) := by
    simp only [G, List.drop_of_length_le (le_of_eq hlen), List.drop_length]
    rw [List.take_of_length_le (by simp [List.length_zip])]
  have h3 : (setES s e 3).length = x.length := by rw [setES_of_ne _ _ (by decide) (by decide), hK]
  refine (run_forN_G c 3 _ G _ ?_ ?_).trans ?_
  rotate_left 2
  · rw [h3, hfin, update_setES _ _ hc9 hc10]
    refine setES_ext (fun t _ _ => ?_) _
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  · simp only [G, List.drop_zero, List.take_zero, List.foldl_nil]
    rw [update_setES _ _ hc9 hc10, update_setES _ _ hc9 hc10]
    refine setES_ext (fun t _ _ => ?_) _
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  · intro j hj w
    rw [h3] at hj
    simp only [G]
    rw [update_setES _ _ hc9 hc10, update_setES _ _ hc9 hc10]
    rw [run_bitB hOL n _ _ (x[j]) ((sufOr x)[j]'(by omega)) (x.drop (j + 1))
      ((sufOr x).drop (j + 1))
      (by rw [Function.update_of_ne (Ne.symm hc21), Function.update_of_ne (by decide),
            Function.update_self]; exact List.drop_eq_getElem_cons hj)
      (by rw [Function.update_of_ne (Ne.symm hc22), Function.update_self]
          exact List.drop_eq_getElem_cons (show j < (sufOr x).length by omega))
      (by simp [Function.update_of_ne hc23.symm, h23]) (by simp [Function.update_of_ne hc24.symm, h24])
      (by simp [Function.update_of_ne hc25.symm, h25]) (by simp [Function.update_of_ne hc26.symm, h26])
      (by simp [Function.update_of_ne hc27.symm, h27]) (by simp [Function.update_of_ne hc28.symm, h28])
      (by simp [Function.update_of_ne hcO.symm, hO21.1, hO21.2.1, hO]) (by simp [Function.update_of_ne hc12.symm, h12])]
    rw [foldl_zip_succ _ _ _ hlen j hj]
    refine setES_ext (fun t _ _ => ?_) _
    simp only [Function.update_apply]
    split_ifs <;> simp_all

/-- **An entry** of the row buffer: its chunks, then the buffer moves by one register. -/
theorem run_entry (n : ℕ) (s : Store 35) (e : ES) (x : List Bool) (rs : List (List Bool))
    (h19 : s 19 = (x :: rs).flatten) (hx : x.length = (s 3).length)
    (h11 : s 11 = ones (s 3).length) (h21 : s 21 = []) (h22 : s 22 = []) (h23 : s 23 = [])
    (h24 : s 24 = []) (h25 : s 25 = []) (h26 : s 26 = []) (h27 : s 27 = []) (h28 : s 28 = [])
    (h33 : s 33 = []) (h15 : s 15 = ones 8) (h16 : s 16 = ones 16) (h17 : s 17 = [true])
    (h18 : s 18 = [false]) (h12 : s 12 = ones n) :
    run entry (setES s e) = setES (Function.update s 19 (rs ++ [x]).flatten) (entM n x e) := by
  simp only [entry, run_seq]
  rw [run_takeW (by decide), setES_of_ne _ _ (by decide) (by decide),
    setES_of_ne _ _ (by decide) (by decide), h11, h19, length_ones, ← hx,
    takeD_flatten_cons x rs rfl, update_setES _ _ (by decide) (by decide)]
  simp (config := {decide := true}) only [run_prim, Prim.apply, setES_of_ne,
    update_setES, Function.update_apply, ↓reduceIte]
  rw [carryOp_sufOp]
  rw [run_bits (Or.inl rfl) n _ e x (by simpa using hx.symm) (by simp) (by simp) (by simp [h23])
    (by simp [h24]) (by simp [h25]) (by simp [h26]) (by simp [h27]) (by simp [h28])
    (by simp [h33]) (by simp [h16]) (by simp [h12])]
  rw [run_chunk (by decide) n _ true false _ (by simp [h25]) (by simp [h26])
    (by simp [h27]) (by simp [h28]) (by simp [h15]) (by simp [h12]) (by simp [h17])
    (by simp [h18])]
  rw [run_rotW (by decide) (by decide) (by decide) _ (by simp [setES, h33]),
    setES_of_ne _ _ (by decide) (by decide), setES_of_ne _ _ (by decide) (by decide),
    update_setES _ _ (by decide) (by decide)]
  simp (config := {decide := true}) only [Function.update_apply, ↓reduceIte, h19, ← hx,
    rotate_flatten_cons x rs rfl]
  congr 1
  funext t
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-- **Reduce the first register** of the row buffer. -/
theorem run_redFirst (s : Store 35) (e : ES) (y r : List Bool) (h19 : s 19 = y ++ r)
    (hy : y.length = (s 3).length) (h11 : s 11 = ones (s 3).length)
    (h20 : s 20 = ones (s 3).length ++ List.replicate r.length false) (h21 : s 21 = [])
    (h27 : s 27 = []) :
    run redFirst (setES s e) = setES (Function.update s 19 (red y ++ r)) e := by
  simp only [redFirst, run_seq]
  rw [run_takeW (by decide), setES_of_ne _ _ (by decide) (by decide),
    setES_of_ne _ _ (by decide) (by decide), h11, h19, length_ones, ← hy,
    takeD_append_of_length rfl, update_setES _ _ (by decide) (by decide)]
  simp (config := {decide := true}) only [run_prim, Prim.apply, run_condCarry,
    setES_of_ne, update_setES, Function.update_apply, ↓reduceIte, h11, h19, h20, ← hy]
  congr 1
  have hdec : decide (y = ones y.length) = y.all id := decide_eq_ones y
  rw [hdec, red_eq]
  have hmask : (ones y.length ++ List.replicate r.length false).length = (y ++ r).length := by simp
  funext t
  simp only [Function.update_apply, hd, carryOp_andNotOp_mask, carryOp_keepOp]
  by_cases h27' : t = 27
  · subst h27'; simp [h27]
  by_cases h21' : t = 21
  · subst h21'; simp [h21]
  by_cases h19' : t = 19
  · subst h19'; cases y.all id <;> simp
  simp [h27', h21', h19']

end Pass2

end SigabaNeo.ComponentMachines.RingParser
