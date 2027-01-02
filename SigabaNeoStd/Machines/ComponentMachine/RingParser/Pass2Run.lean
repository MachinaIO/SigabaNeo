import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Value

/-!
# The check pass: semantics of the whole program

* `run_templates`, `run_init`, `run_fin`: the constant words, the set-up, the verdict.
* `run_pass2'`: the whole pass, on the tapes `A`, `B`, `OK` only.
-/

namespace SigabaNeo.ComponentMachines.RingParser

namespace Pass2

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words
open scoped Prog

/-- The constant words on blank tapes `13`–`18`. -/
theorem run_templates (s : Store 35) (h13 : s 13 = []) (h14 : s 14 = []) (h15 : s 15 = [])
    (h16 : s 16 = []) (h17 : s 17 = []) (h18 : s 18 = []) :
    run templates s = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s 13 (ones 2)) 14 (ones 4)) 15 (ones 8)) 16 (ones 16))
      17 [true]) 18 [false] := by
  simp only [templates, fillT, run_seq, run_repP_snoc, run_prim, Prim.apply]
  simp (config := {decide := true}) only [Function.update_apply, ↓reduceIte, h13, h14, h15, h16,
    h17, h18, List.nil_append]
  rfl

/-- `forN c u (tl 34)`: drop `|s u|` bits of tape `34`. -/
theorem run_tls {c u : Fin 35} (hc34 : c ≠ 34) (s : Store 35) (hc : s c = []) :
    run (forN c u (tl 34)) s = Function.update s 34 ((s 34).drop (s u).length) := by
  rw [run_forN_G c u _ (fun j => Function.update s 34 ((s 34).drop j)) s (by simp)
    (fun j _ w => by
      rw [run_tail, Function.update_of_ne (Ne.symm hc34), Function.update_self, List.tail_drop,
        Function.update_comm hc34, Function.update_idem])]
  rw [Function.update_comm (Ne.symm hc34), show Function.update s c [] = s from
    Function.update_eq_self_iff.mpr hc.symm]

theorem run_tls2 (s : Store 35) (h31 : s 31 = []) (h32 : s 32 = []) :
    run (forN 31 2 (forN 32 3 (tl 34))) s =
      Function.update s 34 ((s 34).drop ((s 2).length * (s 3).length)) := by
  rw [run_forN_G 31 2 _ (fun j => Function.update s 34 ((s 34).drop (j * (s 3).length))) s
      (by simp)
    (fun j _ w => by
      rw [run_tls (by decide) _ (by simp [h32])]
      have hd : ((s 34).drop (j * (s 3).length)).drop (s 3).length =
          (s 34).drop ((j + 1) * (s 3).length) := by rw [List.drop_drop]; congr 1; ring
      funext t
      by_cases h34 : t = 34
      · subst h34; simp [hd]
      · by_cases h31' : t = 31
        · subst h31'; simp
        · simp [h34, h31'])]
  rw [Function.update_comm (by decide), show Function.update s 31 [] = s from
    Function.update_eq_self_iff.mpr h31.symm]

theorem run_tls3 (s : Store 35) (h30 : s 30 = []) (h31 : s 31 = []) (h32 : s 32 = []) :
    run (forP 30 1 (forN 31 2 (forN 32 3 (tl 34)))) s =
      Function.update s 34
        ((s 34).drop (((s 1).length - 1) * ((s 2).length * (s 3).length))) := by
  rw [run_forP_G 30 1 _ (fun j => Function.update s 34
      ((s 34).drop (j * ((s 2).length * (s 3).length)))) s (by simp)
    (fun j _ w => by
      rw [run_tls2 _ (by simp [h31]) (by simp [h32])]
      have hd : ((s 34).drop (j * ((s 2).length * (s 3).length))).drop
          ((s 2).length * (s 3).length) =
          (s 34).drop ((j + 1) * ((s 2).length * (s 3).length)) := by
        rw [List.drop_drop]; congr 1; ring
      funext t
      by_cases h34 : t = 34
      · subst h34; simp [hd]
      · by_cases h30' : t = 30
        · subst h30'; simp
        · simp [h34, h30'])]
  rw [List.length_tail, Function.update_comm (by decide), show Function.update s 30 [] = s from
    Function.update_eq_self_iff.mpr h30.symm]

/-- **The set-up**: the constant tapes, the cursor state `⟨false, CL⟩`, zero registers `A`, `B`
and the word `TNK`. -/
theorem run_init (s : Store 35) (h18 : s 18 = [false]) (h30 : s 30 = []) (h31 : s 31 = [])
    (h32 : s 32 = []) :
    run init s = setES (Function.update (Function.update (Function.update (Function.update
      (Function.update s 11 (ones (s 3).length)) 12 (ones (s 0).length)) 6
      (List.replicate (s 4).length false)) 7 (List.replicate (s 5).length false)) 34
      ((s 4).drop (((s 1).length - 1) * ((s 2).length * (s 3).length)))) ⟨false, s 0⟩ := by
  simp only [init, run_seq, car, run_prim, Prim.apply, run_setZero]
  rw [run_tls3 _ (by simp [h30]) (by simp [h31]) (by simp [h32])]
  simp (config := {decide := true}) only [Function.update_apply, ↓reduceIte, carryOp_oneAllOp,
    h18]
  funext t
  simp only [setES, Function.update_apply]
  split_ifs <;> simp_all

/-- **The verdict**, then blank scratch tapes. -/
theorem run_fin (S : Store 35) (e : ES) :
    run fin (setES S e) =
      Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update S 8 [okOf e]) 9 []) 10 []) 11 []) 12 [])
      13 []) 14 []) 15 []) 16 []) 17 []) 18 []) 34 [] := by
  simp only [fin, run_seq, car, run_prim, Prim.apply]
  funext t
  fin_cases t <;> simp [setES, okOf, norOp, carryOp_one']

theorem length_headD_regs {K : ℕ} {l : List (List Bool)} (h : Regs K l) (hl : l ≠ []) :
    (l.headD []).length = K := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => exact h a (by simp)

theorem length_aOut (K N : ℕ) (hN : 1 ≤ N) (r0s : List (List (List Bool)))
    (hr : ∀ r0 ∈ r0s, Regs K r0 ∧ r0.length = N) :
    (aOut N r0s).flatten.length = r0s.length * (N * K) := by
  induction r0s with
  | nil => simp [aOut]
  | cons r0 rs ih =>
    have hrs : ∀ r0 ∈ rs, Regs K r0 ∧ r0.length = N := fun r hr' => hr r (by simp [hr'])
    obtain ⟨hreg, hl⟩ := hr r0 (by simp)
    have hreg' : Regs K (r0.map red) := hreg.map red (fun x hx => by rw [length_red, hx])
    have hrows : Regs K ((rowsOf N (r0.map red)).map fun row => row.headD []) := by
      intro x hx
      simp only [rowsOf, List.map_map, List.mem_map, List.mem_range] at hx
      obtain ⟨j, -, rfl⟩ := hx
      have hjl := negrot_iter_length (row := r0.map red) (by simp [hl]) hN j
      exact length_headD_regs (negrot_iter_regs hreg' j)
        (by intro h; have := congrArg List.length h; rw [hjl] at this; simp at this; omega)
    have h1 : aOut N (r0 :: rs) = (rowsOf N (r0.map red)).map (fun row => row.headD []) ++
        aOut N rs := by simp [aOut]
    rw [h1, List.flatten_append, List.length_append, length_flatten_regs hrows, ih hrs,
      List.length_map, length_rowsOf, List.length_cons]
    ring

theorem length_R0 (K N : ℕ) (r0s : List (List (List Bool)))
    (hr : ∀ r0 ∈ r0s, Regs K r0 ∧ r0.length = N) :
    (r0s.map List.flatten).flatten.length = r0s.length * (N * K) := by
  rw [length_flatten_regs (K := N * K), List.length_map]
  intro x hx
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hreg, hl⟩ := hr r0 hr0
  rw [length_flatten_regs hreg, hl]

/-- **The whole pass**, with registers of `K = |s 3|` bits. -/
theorem run_pass2' (s : Store 35) (r0s : List (List (List Bool))) (bvs : List (List Bool))
    (hN : 1 ≤ (s 2).length) (hr0s : r0s.length = (s 1).length)
    (hr0 : ∀ r0 ∈ r0s, Regs (s 3).length r0 ∧ r0.length = (s 2).length)
    (hbvs : bvs.length = (s 1).length * (s 2).length) (hbv : Regs (s 3).length bvs)
    (h4 : s 4 = (r0s.map List.flatten).flatten) (h5 : s 5 = bvs.flatten)
    (hblank : ∀ t : Fin 35, 9 ≤ t.val → s t = []) :
    run pass2 s = Function.update (Function.update (Function.update s 6
      (aOut (s 2).length r0s).flatten) 7 (bOut bvs).flatten) 8
      [checkOk (s 2).length r0s bvs (s 0)] := by
  have hb : ∀ t : Fin 35, 9 ≤ t.val → s t = [] := hblank
  have h13 := hb 13 (by decide); have h14 := hb 14 (by decide); have h15 := hb 15 (by decide)
  have h16 := hb 16 (by decide); have h17 := hb 17 (by decide); have h18 := hb 18 (by decide)
  have h19 := hb 19 (by decide); have h20 := hb 20 (by decide); have h21 := hb 21 (by decide)
  have h22 := hb 22 (by decide); have h23 := hb 23 (by decide); have h24 := hb 24 (by decide)
  have h25 := hb 25 (by decide); have h26 := hb 26 (by decide); have h27 := hb 27 (by decide)
  have h28 := hb 28 (by decide); have h29 := hb 29 (by decide); have h30 := hb 30 (by decide)
  have h31 := hb 31 (by decide); have h32 := hb 32 (by decide); have h33 := hb 33 (by decide)
  have h9 := hb 9 (by decide); have h10 := hb 10 (by decide); have h11 := hb 11 (by decide)
  have h12 := hb 12 (by decide); have h34 := hb 34 (by decide)
  rw [pass2, run_seq, run_templates s h13 h14 h15 h16 h17 h18]
  set sT := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s 13 (ones 2)) 14 (ones 4)) 15 (ones 8)) 16 (ones 16))
      17 [true]) 18 [false] with hsT
  simp only [main, run_seq]
  rw [run_init sT (by simp [hsT]) (by simp [hsT, h30]) (by simp [hsT, h31]) (by simp [hsT, h32])]
  have hT : ∀ t : Fin 35, t.val < 13 ∨ 18 < t.val → sT t = s t := by
    intro t ht
    simp only [hsT, Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; simp at ht)
  rw [hT 0 (by decide), hT 1 (by decide), hT 2 (by decide), hT 3 (by decide), hT 4 (by decide),
    hT 5 (by decide)]
  set S0 := Function.update (Function.update (Function.update (Function.update
      (Function.update sT 11 (ones (s 3).length)) 12 (ones (s 0).length)) 6
      (List.replicate (s 4).length false)) 7 (List.replicate (s 5).length false)) 34
      ((s 4).drop (((s 1).length - 1) * ((s 2).length * (s 3).length))) with hS0
  have hc0 : Ctx (s 0).length S0 := by
    constructor <;> simp [hS0, hsT, h21, h22, h23, h24, h25, h26, h27, h28, h29]
  have hR0 : (s 4).length = (s 1).length * ((s 2).length * (s 3).length) := by
    rw [h4, length_R0 _ _ _ hr0, hr0s]
  rw [run_elems (s 0).length S0 ⟨false, s 0⟩ r0s (by simpa [hS0, hsT] using hr0)
    (by simp [hS0, hsT, hr0s]) (by simpa [hS0, hsT] using hN) hc0 (by simp [hS0, hsT, h4])
    (fun hne => by
      have hm : 1 ≤ (s 1).length := by
        rw [← hr0s]; exact List.length_pos_iff.mpr hne
      obtain ⟨m', hm'⟩ : ∃ m', (s 1).length = m' + 1 := ⟨(s 1).length - 1, by omega⟩
      simp only [hS0, hsT, Function.update_apply]
      simp (config := {decide := true}) only [↓reduceIte, List.length_drop, hR0, hm',
        Nat.add_sub_cancel, Nat.succ_mul, Nat.add_sub_cancel_left])
    (by simp [hS0, hsT, h19]) (by simp [hS0, hsT, h20]) (by simp [hS0, hsT, h30])
    (by simp [hS0, hsT, h31]) (by simp [hS0, hsT, h32]) (by simp [hS0, hsT, h33])]
  set S1 := Function.update S0 6 (qd (S0 6) (aOut (S0 2).length r0s).flatten) with hS1
  have hc1 : Ctx (s 0).length S1 := hc0.upd (by decide) (by decide) _
  rw [run_chunk (by decide) (s 0).length S1 true false _ hc1.b25 hc1.b26 hc1.b27 hc1.b28 hc1.h13
    hc1.h12 hc1.h17 hc1.h18]
  rw [run_values (s 0).length S1 _ bvs (by simpa [hS1, hS0, hsT] using hbv)
    (by simp [hS1, hS0, hsT, hbvs]) hc1 (by simp [hS1, hS0, hsT, h5]) (by simp [hS1, hS0, hsT, h30])
    (by simp [hS1, hS0, hsT, h31]) (by simp [hS1, hS0, hsT, h32])]
  rw [run_fin]
  have hA : qd (S0 6) (aOut (S0 2).length r0s).flatten = (aOut (s 2).length r0s).flatten := by
    have h2 : S0 2 = s 2 := by simp [hS0, hsT]
    rw [h2]
    apply qd_of_length
    rw [length_aOut _ _ hN _ hr0, hr0s, ← hR0]
    simp [hS0, hsT]
  have hB : qd (S1 7) (bvs.map red).flatten = (bOut bvs).flatten := by
    apply qd_of_length
    rw [length_flatten_regs (hbv.map red (fun x hx => by rw [length_red, hx])),
      List.length_map, ← length_flatten_regs hbv, ← h5]
    simp [hS1, hS0, hsT]
  have hok : okOf (List.foldl (fun e x => valM (s 0).length (red x) e)
      (chk (s 0).length 1 true false
        (List.foldl (fun t r0 => blkM (s 0).length (S0 2).length r0 t) ⟨false, s 0⟩ r0s)) bvs) =
      checkOk (s 2).length r0s bvs (s 0) := by
    have h2 : S0 2 = s 2 := by simp [hS0, hsT]
    rw [h2, checkOk_eq]; rfl
  rw [hB, hok]
  rw [hS1, hA]
  funext t
  fin_cases t <;> simp [hS0, hsT, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h34]

end Pass2

end SigabaNeo.ComponentMachines.RingParser
