import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Elem

/-!
# The check pass: semantics of the loops over ring elements and values

* `run_elems`: the `m` ring elements (`R0` returns to its original word, `A` receives the
  coefficients).
* `run_value`, `run_values`: the `m N` values (`BV` returns to its original word, `B` receives
  the reduced values).
-/

namespace SigabaNeo.ComponentMachines.RingParser

namespace Pass2

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words
open scoped Prog

/-- **A value**: the first register of `BV`. -/
theorem run_value (n : ℕ) (s : Store 35) (e : ES) (x rest : List Bool)
    (h5 : s 5 = x ++ rest) (hx : x.length = (s 3).length) (hc : Ctx n s) (h32 : s 32 = []) :
    run value (setES s e) =
      setES (Function.update (Function.update s 5 (rest ++ x)) 7 (qd (s 7) (red x)))
        (valM n (red x) e) := by
  simp only [value, run_seq]
  rw [run_takeW (by decide), setES_of_ne _ _ (by decide) (by decide),
    setES_of_ne _ _ (by decide) (by decide), hc.h11, h5, length_ones, ← hx,
    takeD_append_of_length rfl, update_setES _ _ (by decide) (by decide)]
  rw [run_rotW (by decide) (by decide) (by decide) _ (by simp [setES, h32]),
    setES_of_ne _ _ (by decide) (by decide), setES_of_ne _ _ (by decide) (by decide),
    update_setES _ _ (by decide) (by decide)]
  simp (config := {decide := true}) only [Function.update_apply, ↓reduceIte, h5, ← hx,
    List.rotate_append_length_eq]
  simp (config := {decide := true}) only [run_prim, Prim.apply, run_condCarry, setES_of_ne, update_setES, Function.update_apply, ↓reduceIte, hc.h11, ← hx]
  have hred : (if hd [decide (x = ones x.length)] = true then (carryOp zeroOp x x).2
      else (carryOp keepOp x x).2) = red x := by
    rw [decide_eq_ones, red_eq, carryOp_zeroOp_snd, carryOp_keepOp]; rfl
  rw [hred]
  have hS : Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update s 21 x) 5 (rest ++ x)) 27 [decide (x = ones x.length)]) 21 (red x)) 27 [])
      29 (red x) = Function.update (Function.update (Function.update s 5 (rest ++ x)) 21 (red x))
      29 (red x) := by
    funext t; simp only [Function.update_apply]; split_ifs <;> simp_all [hc.b27]
  rw [hS, run_outW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [setES, h32]) (by simp [setES, length_red, hx])]
  simp (config := {decide := true}) only [setES_of_ne, update_setES, Function.update_apply,
    ↓reduceIte, carryOp_sufOp]
  set s1 := Function.update (Function.update (Function.update s 5 (rest ++ x)) 21 (red x)) 7
    (qd (s 7) (red x)) with hs1
  set S2 := Function.update (Function.update s1 21 (red x)) 22 (sufOr (red x)) with hS2
  have hS2' : Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s 5 (rest ++ x)) 21 (red x)) 29 (red x)) 7
      (qd (s 7) (red x))) 29 []) 22 (red x)) 22 (sufOr (red x)) = S2 := by
    funext t; simp only [hS2, hs1, Function.update_apply]; split_ifs <;> simp_all [hc.b29]
  rw [hS2', run_bits (Or.inr rfl) n S2 e (red x) (by simp [hS2, hs1, length_red, hx])
    (by simp [hS2]) (by simp [hS2]) (by simp [hS2, hs1, hc.b23]) (by simp [hS2, hs1, hc.b24])
    (by simp [hS2, hs1, hc.b25]) (by simp [hS2, hs1, hc.b26]) (by simp [hS2, hs1, hc.b27])
    (by simp [hS2, hs1, hc.b28]) (by simp [hS2, hs1, h32]) (by simp [hS2, hs1, hc.h14])
    (by simp [hS2, hs1, hc.h12])]
  rw [run_chunk (by decide) n _ true false _ (by simp [hS2, hs1, hc.b25])
    (by simp [hS2, hs1, hc.b26]) (by simp [hS2, hs1, hc.b27]) (by simp [hS2, hs1, hc.b28])
    (by simp [hS2, hs1, hc.h13]) (by simp [hS2, hs1, hc.h12]) (by simp [hS2, hs1, hc.h17])
    (by simp [hS2, hs1, hc.h18])]
  congr 1
  funext t; simp only [hS2, hs1, Function.update_apply]; split_ifs <;> simp_all [hc.b21, hc.b22]

/-- **`N` values**: the first `N` registers of `BV`. -/
theorem run_valuesRow (n : ℕ) (s : Store 35) (e : ES) (vs : List (List Bool)) (rest : List Bool)
    (hreg : Regs (s 3).length vs) (hlen : vs.length = (s 2).length) (hc : Ctx n s)
    (h5 : s 5 = vs.flatten ++ rest) (h31 : s 31 = []) (h32 : s 32 = []) :
    run (forN 31 2 value) (setES s e) =
      setES (Function.update (Function.update s 5 (rest ++ vs.flatten)) 7
        (qd (s 7) (vs.map red).flatten)) (vs.foldl (fun s x => valM n (red x) s) e) := by
  rw [run_forN_G 31 2 _ (fun i => setES (Function.update (Function.update s 5
      ((vs.drop i).flatten ++ rest ++ (vs.take i).flatten)) 7
      (qd (s 7) ((vs.take i).map red).flatten)) ((vs.take i).foldl (fun s x => valM n (red x) s) e)) _
    (by
      simp only [List.drop_zero, List.take_zero, List.map_nil, List.flatten_nil, List.append_nil,
        qd_nil, List.foldl_nil, ← h5, Function.update_eq_self])
    (fun i hi w => by
      have hi' : i < vs.length := by rw [hlen]; simpa [setES_of_ne] using hi
      obtain ⟨hd1, ht1⟩ := drop_take_succ vs i hi'
      set s' := Function.update (Function.update (Function.update s 5
        ((vs.drop i).flatten ++ rest ++ (vs.take i).flatten)) 7
        (qd (s 7) ((vs.take i).map red).flatten)) 31 w with hs'
      rw [update_setES _ _ (by decide) (by decide), ← hs',
        run_value n s' _ vs[i] ((vs.drop (i + 1)).flatten ++ rest ++ (vs.take i).flatten)
          (by rw [hs', Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self, hd1, List.flatten_cons, List.append_assoc, List.append_assoc,
            List.append_assoc])
          (by simp [hs']; exact hreg _ (List.getElem_mem hi'))
          (((hc.upd (by decide) (by decide) _).upd (by decide) (by decide) _).upd (by decide)
            (by decide) _)
          (by simp [hs', h32])]
      rw [update_setES _ _ (by decide) (by decide), ht1, List.foldl_append]
      congr 1
      funext t
      by_cases h5' : t = 5
      · subst h5'; simp (config := {decide := true}) only [hs', Function.update_apply, ↓reduceIte]
        simp only [List.flatten_append, List.flatten_singleton, List.append_assoc]
      · by_cases h7 : t = 7
        · subst h7
          simp (config := {decide := true}) only [hs', Function.update_apply, ↓reduceIte]
          simp only [qd_append, List.map_append, List.flatten_append, List.map_singleton,
            List.flatten_singleton]
        · by_cases h31' : t = 31
          · subst h31'; simp [hs']
          · simp [hs', h5', h7, h31'])]
  rw [setES_of_ne _ _ (by decide) (by decide), ← hlen, List.drop_length, List.take_length,
    update_setES _ _ (by decide) (by decide)]
  congr 1
  funext t
  by_cases h31' : t = 31
  · subst h31'; simp [h31]
  · simp [h31']

/-- **The values**: `m` rounds of `N` registers of `BV`. -/
theorem run_values (n : ℕ) (s : Store 35) (e : ES) (bvs : List (List Bool))
    (hreg : Regs (s 3).length bvs) (hlen : bvs.length = (s 1).length * (s 2).length)
    (hc : Ctx n s) (h5 : s 5 = bvs.flatten) (h30 : s 30 = []) (h31 : s 31 = [])
    (h32 : s 32 = []) :
    run (forN 30 1 (forN 31 2 value)) (setES s e) =
      setES (Function.update s 7 (qd (s 7) (bvs.map red).flatten))
        (bvs.foldl (fun s x => valM n (red x) s) e) := by
  rw [run_forN_G 30 1 _ (fun j => setES (Function.update (Function.update s 5
      ((bvs.drop (j * (s 2).length)).flatten ++ (bvs.take (j * (s 2).length)).flatten)) 7
      (qd (s 7) ((bvs.take (j * (s 2).length)).map red).flatten))
      ((bvs.take (j * (s 2).length)).foldl (fun s x => valM n (red x) s) e)) _
    (by
      simp only [zero_mul, List.drop_zero, List.take_zero, List.map_nil, List.flatten_nil,
        List.append_nil, qd_nil, List.foldl_nil, ← h5, Function.update_eq_self])
    (fun j hj w => by
      have hj' : j < (s 1).length := by simpa [setES_of_ne] using hj
      have hle : j * (s 2).length + (s 2).length ≤ bvs.length := by
        rw [hlen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj'
      set vs := (bvs.drop (j * (s 2).length)).take (s 2).length with hvs
      have hdrop : bvs.drop (j * (s 2).length) = vs ++ bvs.drop (j * (s 2).length + (s 2).length) := by
        rw [hvs, ← List.drop_drop, List.take_append_drop]
      have htake : bvs.take ((j + 1) * (s 2).length) = bvs.take (j * (s 2).length) ++ vs := by
        rw [Nat.succ_mul, List.take_add]
      have hvl : vs.length = (s 2).length := by
        rw [hvs, List.length_take, List.length_drop]; omega
      set s' := Function.update (Function.update (Function.update s 5
        ((bvs.drop (j * (s 2).length)).flatten ++ (bvs.take (j * (s 2).length)).flatten)) 7
        (qd (s 7) ((bvs.take (j * (s 2).length)).map red).flatten)) 30 w with hs'
      rw [update_setES _ _ (by decide) (by decide), ← hs',
        run_valuesRow n s' _ vs ((bvs.drop (j * (s 2).length + (s 2).length)).flatten ++
          (bvs.take (j * (s 2).length)).flatten)
          (by simpa [hs'] using (hreg.drop _).take _) (by simp [hs', hvl])
          (((hc.upd (by decide) (by decide) _).upd (by decide) (by decide) _).upd (by decide)
            (by decide) _)
          (by
            rw [hs', Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_self, hdrop, List.flatten_append, List.append_assoc])
          (by simp [hs', h31]) (by simp [hs', h32])]
      rw [update_setES _ _ (by decide) (by decide), htake, List.foldl_append, Nat.succ_mul]
      congr 1
      funext t
      by_cases h5' : t = 5
      · subst h5'
        simp (config := {decide := true}) only [hs', Function.update_apply, ↓reduceIte]
        simp only [List.flatten_append, List.append_assoc]
      · by_cases h7 : t = 7
        · subst h7
          simp (config := {decide := true}) only [hs', Function.update_apply, ↓reduceIte]
          simp only [qd_append, List.map_append, List.flatten_append]
        · by_cases h30' : t = 30
          · subst h30'; simp [hs']
          · simp [hs', h5', h7, h30'])]
  rw [setES_of_ne _ _ (by decide) (by decide), ← hlen, List.drop_length, List.take_length,
    List.flatten_nil, List.nil_append, ← h5, Function.update_eq_self, update_setES _ _ (by decide) (by decide)]
  congr 1
  funext t
  by_cases h30' : t = 30
  · subst h30'; simp [h30]
  · simp [h30']

/-- **The ring elements.** -/
theorem run_elems (n : ℕ) (s : Store 35) (e : ES) (r0s : List (List (List Bool)))
    (hr : ∀ r0 ∈ r0s, Regs (s 3).length r0 ∧ r0.length = (s 2).length)
    (hlen : r0s.length = (s 1).length) (hN : 1 ≤ (s 2).length) (hc : Ctx n s)
    (h4 : s 4 = (r0s.map List.flatten).flatten)
    (h34 : r0s ≠ [] → (s 34).length = (s 2).length * (s 3).length) (h19 : s 19 = [])
    (h20 : s 20 = []) (h30 : s 30 = []) (h31 : s 31 = []) (h32 : s 32 = []) (h33 : s 33 = []) :
    run (forN 30 1 elem) (setES s e) =
      setES (Function.update s 6 (qd (s 6) (aOut (s 2).length r0s).flatten))
        (r0s.foldl (fun t r0 => blkM n (s 2).length r0 t) e) := by
  rw [run_forN_G 30 1 _ (fun j => setES (Function.update (Function.update s 4
      ((r0s.drop j ++ r0s.take j).map List.flatten).flatten) 6
      (qd (s 6) (aOut (s 2).length (r0s.take j)).flatten))
      ((r0s.take j).foldl (fun e r0 => blkM n (s 2).length r0 e) e)) _
    (by
      simp only [List.drop_zero, List.take_zero, List.append_nil, aOut, List.flatMap_nil,
        List.flatten_nil, qd_nil, List.foldl_nil, ← h4, Function.update_eq_self])
    (fun j hj w => by
      have hj' : j < r0s.length := by rw [hlen]; simpa [setES_of_ne] using hj
      obtain ⟨hd1, ht1⟩ := drop_take_succ r0s j hj'
      obtain ⟨hreg, hl⟩ := hr _ (List.getElem_mem hj')
      set s' := Function.update (Function.update (Function.update s 4
        ((r0s.drop j ++ r0s.take j).map List.flatten).flatten) 6
        (qd (s 6) (aOut (s 2).length (r0s.take j)).flatten)) 30 w with hs'
      rw [update_setES _ _ (by decide) (by decide), ← hs',
        run_elem n s' _ r0s[j] ((r0s.drop (j + 1) ++ r0s.take j).map List.flatten).flatten
          (by simpa [hs'] using hreg) (by simp [hs', hl]) (by simpa [hs'] using hN)
          (((hc.upd (by decide) (by decide) _).upd (by decide) (by decide) _).upd (by decide)
            (by decide) _)
          (by
            rw [hs', Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_self, hd1]
            simp only [List.cons_append, List.map_cons, List.flatten_cons])
          (by simp [hs', h34 (List.ne_nil_of_length_pos (by omega))]) (by simp [hs', h19]) (by simp [hs', h20]) (by simp [hs', h31])
          (by simp [hs', h32]) (by simp [hs', h33])]
      rw [update_setES _ _ (by decide) (by decide), ht1, List.foldl_append]
      congr 1
      funext t
      by_cases h4' : t = 4
      · subst h4'
        simp (config := {decide := true}) only [hs', Function.update_apply, ↓reduceIte]
        simp only [List.map_append, List.flatten_append, List.append_assoc, List.map_cons,
          List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      · by_cases h6 : t = 6
        · subst h6
          simp (config := {decide := true}) only [hs', Function.update_apply, ↓reduceIte]
          simp only [qd_append, aOut, List.flatMap_append, List.flatten_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
        · by_cases h30' : t = 30
          · subst h30'; simp [hs']
          · simp [hs', h4', h6, h30'])]
  rw [setES_of_ne _ _ (by decide) (by decide), ← hlen, List.drop_length, List.take_length,
    List.nil_append, ← h4, Function.update_eq_self, update_setES _ _ (by decide) (by decide)]
  congr 1
  funext t
  by_cases h30' : t = 30
  · subst h30'; simp [h30]
  · simp [h30']

end Pass2

end SigabaNeo.ComponentMachines.RingParser
