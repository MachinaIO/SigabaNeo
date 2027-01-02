import SigabaNeoStd.Machines.ComponentMachine.RingParser.OutTrans

/-!
# The output phase: one pass

`onePass` turns the registers `a` on `X` (tape `15`; `R · N` registers of `K` bits, row-major,
`R = mk + 1 + K b2 + K b2` with `mk = mb + K`, `b2 = 2b`) into the three port words of `a` on
`O1, O2, O3` (tapes `16, 17, 18`): the formatted registers of the first `mk` rows, of row `mk`,
and of the helper rows in the order `hOrder` (`run_onePass`). `X` ends blank.
-/

namespace SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace OutTM

/-- **One pass**: format the three regions, transpose the helper rows. -/
def onePass : Prog 27 := .seq fmtO1 (.seq fmtO2 (.seq fmtY trans))

/-! ### Lists -/

theorem flatMap_chunks (f : List Bool → List Bool) (N : ℕ) : ∀ (c : ℕ) (l : List (List Bool)),
    l.length = c * N →
      l.flatMap f = ((List.range c).map fun m => ((l.drop (m * N)).take N).flatMap f).flatten
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; simp
  | c + 1, l, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
    conv_lhs => rw [← List.take_append_drop N l, List.flatMap_append]
    rw [flatMap_chunks f N c (l.drop N) (by simp [h, Nat.succ_mul]), zero_mul, List.drop_zero]
    congr 2
    refine List.map_congr_left fun m _ => ?_
    simp only [Function.comp, List.drop_drop, Nat.succ_eq_add_one]
    congr 3
    ring

/-- The formatted helper rows, one block per row. -/
def hBlocks (N K Kp mk b2 : ℕ) (a : List (List Bool)) : List (List Bool) :=
  (List.range (2 * K * b2)).map fun m => (rowAt N a (mk + 1 + m)).flatMap (fmtW Kp)

theorem flatten_hBlocks {N K Kp mk b2 : ℕ} (a : List (List Bool))
    (ha : a.length = (mk + 1 + 2 * K * b2) * N) :
    ((a.drop (mk * N)).drop N).flatMap (fmtW Kp) = (hBlocks N K Kp mk b2 a).flatten := by
  rw [flatMap_chunks (fmtW Kp) N (2 * K * b2) _ (by simp [ha]; ring_nf; omega), hBlocks]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp only [rowAt, List.drop_drop]
  congr 3
  ring

theorem blocks_hBlocks {N K Kp mk b2 : ℕ} (a : List (List Bool))
    (ha : a.length = (mk + 1 + 2 * K * b2) * N) (hK : 1 ≤ K) (hb : 1 ≤ b2) :
    Blocks N Kp (hBlocks N K Kp mk b2 a) := by
  refine ⟨?_, ?_⟩
  · rw [← List.length_pos_iff, hBlocks, List.length_map, List.length_range]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hK) hb
  · intro x hx
    simp only [hBlocks, List.mem_map, List.mem_range] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    rw [length_flatMap_fmtW, rowAt, List.length_take, List.length_drop, ha]
    have : (mk + 1 + m + 1) * N ≤ (mk + 1 + 2 * K * b2) * N := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.min_eq_left (by rw [Nat.add_mul] at this; omega)]

theorem length_hBlocks (N K Kp mk b2 : ℕ) (a : List (List Bool)) :
    (hBlocks N K Kp mk b2 a).length = 2 * K * b2 := by simp [hBlocks]

/-- The helper port word as blocks. -/
theorem hOrder_fmt (mb K b N Kp : ℕ) (a : List (List Bool)) :
    (hOrder mb K b N a).flatMap (fmtW Kp) = (List.range (2 * b)).flatMap fun j =>
      (List.range K).flatMap (fun i => (hBlocks N K Kp (mb + K) (2 * b) a).getD
        (K * (2 * b) + i * (2 * b) + j) []) ++
      (List.range K).flatMap (fun i => (hBlocks N K Kp (mb + K) (2 * b) a).getD
        (i * (2 * b) + j) []) := by
  rw [hOrder, List.flatMap_assoc]
  refine List.flatMap_congr fun j hj => ?_
  rw [List.mem_range] at hj
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append,
    List.flatMap_assoc]
  congr 1 <;> refine List.flatMap_congr fun i hi => ?_ <;> rw [List.mem_range] at hi
  · have hlt : K * (2 * b) + i * (2 * b) + j < 2 * K * (2 * b) := by nlinarith
    rw [List.getD_eq_getElem _ _ (by rw [length_hBlocks]; exact hlt)]
    simp only [hBlocks, List.getElem_map, List.getElem_range]
    congr 2; ring
  · have hlt : i * (2 * b) + j < 2 * K * (2 * b) := by nlinarith
    rw [List.getD_eq_getElem _ _ (by rw [length_hBlocks]; exact hlt)]
    simp only [hBlocks, List.getElem_map, List.getElem_range]
    congr 2; ring

/-! ### The transpose without helper rows -/

theorem run_cloop_nil (C U : Fin 27) (body : Prog 27) (t : Store 27) (hU : t U = [])
    (hC : t C = []) : run (cloop C U body) t = t := by
  rw [cloop, run_seq, run_copy, hU, upd_nil hC, run_loop_roundStep, hC]; rfl

theorem run_trans_nil (t : Store 27) (h13 : t 13 = []) (h22 : t 22 = []) (h23 : t 23 = []) :
    run trans t = Function.update t 19 [] := by
  have hp : run tpre t = t := by
    have := run_cloop_fam 22 (cloop 23 13 (blkB false)) (fun t _ => t)
      (fun t => t 13 = [] ∧ t 23 = []) 0 0 10 (fun _ _ _ => rfl)
      (fun t w h => ⟨by simp [h.1], by simp [h.2]⟩)
      (fun t m h _ => run_cloop_nil 23 13 _ t h.1 h.2) t 0 ⟨h13, h23⟩ (by simp)
    rw [tpre, this, upd_nil h22]
  rw [trans, run_seq, hp, run_seq, tmain, run_cloop_nil 22 13 _ t h13 h22, run_clear]

theorem maxLe_trans_nil {M : ℕ} (t : Store 27) (h13 : t 13 = []) (h22 : t 22 = [])
    (h23 : t 23 = []) (hL : LenLe M t) : MaxLe M trans t := by
  have hp : run tpre t = t := by
    have := run_cloop_fam 22 (cloop 23 13 (blkB false)) (fun t _ => t)
      (fun t => t 13 = [] ∧ t 23 = []) 0 0 10 (fun _ _ _ => rfl)
      (fun t w h => ⟨by simp [h.1], by simp [h.2]⟩)
      (fun t m h _ => run_cloop_nil 23 13 _ t h.1 h.2) t 0 ⟨h13, h23⟩ (by simp)
    rw [tpre, this, upd_nil h22]
  refine ⟨?_, ?_⟩
  · refine maxLe_cloop_fam 22 (cloop 23 13 (blkB false)) (fun t _ => t)
      (fun t => t 13 = [] ∧ t 23 = []) 0 0 10 (fun _ _ _ => rfl)
      (fun t w h => ⟨by simp [h.1], by simp [h.2]⟩)
      (fun t m h _ => run_cloop_nil 23 13 _ t h.1 h.2) t 0 ⟨h13, h23⟩ (by simp) hL.maxLen ?_
    intro w j hj hw
    have hL' := hL.update 22 (hw.trans (hL 10))
    refine ⟨hL'.maxLen, hL'.maxLen, ?_⟩
    intro i hi
    simp [h13] at hi
  rw [hp]
  refine ⟨⟨hL.maxLen, ?_⟩, ?_⟩
  · intro i hi; simp [h13] at hi
  · rw [tmain, run_cloop_nil 22 13 _ t h13 h22]; exact hL.maxLen

/-! ### One pass -/

/-- The words of the three ports of `a`. -/
def portW (mb K b N Kp : ℕ) (a : List (List Bool)) : List (List Bool) :=
  [(a.take ((mb + K) * N)).flatMap (fmtW Kp), (rowAt N a (mb + K)).flatMap (fmtW Kp),
    (hOrder mb K b N a).flatMap (fmtW Kp)]

/-- The hypotheses of a pass: `a` on `X`, the unary words, blank scratch tapes. -/
structure PassIn (mb K b N Kp : ℕ) (a : List (List Bool)) (t : Store 27) : Prop where
  regs : ∀ x ∈ a, x.length = K
  len : a.length = (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N
  hK : 1 ≤ K
  x : t 15 = a.flatten
  blank : ∀ i : Fin 27, 16 ≤ i.val → t i = []
  uN : (t 9).length = N
  uK : (t 10).length = K
  uKp : (t 11).length = Kp
  umk : (t 12).length = mb + K
  ub : (t 13).length = 2 * b

theorem PassIn.fp {mb K b N Kp : ℕ} {a : List (List Bool)} {t : Store 27}
    (h : PassIn mb K b N Kp a t) : FP K Kp t :=
  ⟨h.blank 20 (by simp), h.blank 21 (by simp), h.blank 24 (by simp), h.uK, h.uKp⟩

/-- The stores of a pass after each formatting phase. -/
def pS1 (mb K N Kp : ℕ) (a : List (List Bool)) (t : Store 27) : Store 27 :=
  fS Kp 16 a t ((mb + K) * N)
def pS2 (mb K N Kp : ℕ) (a : List (List Bool)) (t : Store 27) : Store 27 :=
  fS Kp 17 (a.drop ((mb + K) * N)) (pS1 mb K N Kp a t) N
def pS3 (mb K b N Kp : ℕ) (a : List (List Bool)) (t : Store 27) : Store 27 :=
  fS Kp 19 ((a.drop ((mb + K) * N)).drop N) (pS2 mb K N Kp a t) (K * (2 * b * (N * 2)))

theorem fS_ne {Kp : ℕ} {O : Fin 27} (r : List (List Bool)) (t : Store 27) (m : ℕ) {u : Fin 27}
    (h15 : u ≠ 15) (hO : u ≠ O) : fS Kp O r t m u = t u := fS_U r t m h15 hO

theorem pass_len {mb K b N : ℕ} {a : List (List Bool)}
    (h : a.length = (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N) :
    a.length = (mb + K + 1 + 2 * K * (2 * b)) * N := by rw [h]; ring

theorem pass_len2 {mb K b N : ℕ} {a : List (List Bool)}
    (hl : a.length = (mb + K + 1 + 2 * K * (2 * b)) * N) :
    (a.drop ((mb + K) * N)).length = (1 + 2 * K * (2 * b)) * N := by
  simp only [List.length_drop, hl]
  rw [show (mb + K + 1 + 2 * K * (2 * b)) * N = (mb + K) * N + (1 + 2 * K * (2 * b)) * N by
    ring]
  omega

theorem pass_len3 {mb K b N : ℕ} {a : List (List Bool)}
    (hl : a.length = (mb + K + 1 + 2 * K * (2 * b)) * N) :
    ((a.drop ((mb + K) * N)).drop N).length = K * (2 * b * (N * 2)) := by
  rw [List.length_drop, pass_len2 hl]
  rw [show (1 + 2 * K * (2 * b)) * N = N + K * (2 * b * (N * 2)) by ring]
  omega

theorem pS1_ne {mb K N Kp : ℕ} (a : List (List Bool)) (t : Store 27) {u : Fin 27}
    (h15 : u ≠ 15) (h16 : u ≠ 16) : pS1 mb K N Kp a t u = t u := fS_U a t _ h15 h16

theorem pS2_ne {mb K N Kp : ℕ} (a : List (List Bool)) (t : Store 27) {u : Fin 27}
    (h15 : u ≠ 15) (h16 : u ≠ 16) (h17 : u ≠ 17) : pS2 mb K N Kp a t u = t u := by
  rw [pS2, fS_U _ _ _ h15 h17, pS1_ne a t h15 h16]

theorem pass_s1 {mb K b N Kp : ℕ} {a : List (List Bool)} {t : Store 27}
    (h : PassIn mb K b N Kp a t) : run fmtO1 t = pS1 mb K N Kp a t := by
  have hl := pass_len h.len
  have e0 : fS Kp 16 a t 0 = t := fS_zero tgt16 a t h.x
  conv_lhs => rw [← e0]
  rw [run_fmtO1 a h.regs t h.fp (h.blank 22 (by simp)) (h.blank 23 (by simp)) h.uN h.umk 0
    (by rw [hl, zero_add]; exact Nat.mul_le_mul_right _ (by omega)), zero_add]
  rfl

theorem pass_fp1 {mb K b N Kp : ℕ} {a : List (List Bool)} {t : Store 27}
    (h : PassIn mb K b N Kp a t) : FP K Kp (pS1 mb K N Kp a t) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.fp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [pS1, fS, *]

theorem pass_e1 {mb K N Kp : ℕ} (a : List (List Bool)) (t : Store 27) :
    fS Kp 17 (a.drop ((mb + K) * N)) (pS1 mb K N Kp a t) 0 = pS1 mb K N Kp a t :=
  fS_zero tgt17 _ _ (by simp [pS1, fS])

theorem pass_s2 {mb K b N Kp : ℕ} {a : List (List Bool)} {t : Store 27}
    (h : PassIn mb K b N Kp a t) : run fmtO2 (pS1 mb K N Kp a t) = pS2 mb K N Kp a t := by
  have hl2 := pass_len2 (pass_len h.len)
  conv_lhs => rw [← pass_e1 a t]
  rw [run_fmtO2 (N := N) _ (fun x hx => h.regs x (List.mem_of_mem_drop hx)) _ (pass_fp1 h)
      (by simp [pS1, fS, h.blank 23 (by simp)]) (by simp [pS1, fS, h.uN]) 0
      (by rw [hl2, zero_add]; exact Nat.le_mul_of_pos_left _ (by omega)), zero_add]
  rfl

theorem pass_fp2 {mb K b N Kp : ℕ} {a : List (List Bool)} {t : Store 27}
    (h : PassIn mb K b N Kp a t) : FP K Kp (pS2 mb K N Kp a t) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := pass_fp1 h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [pS2, fS, *]

theorem pass_e2 {mb K N Kp : ℕ} (a : List (List Bool)) (t : Store 27) :
    fS Kp 19 ((a.drop ((mb + K) * N)).drop N) (pS2 mb K N Kp a t) 0 = pS2 mb K N Kp a t :=
  fS_zero tgt19 _ _ (by
    simp only [pS2, fS, Function.update_of_ne (show (15 : Fin 27) ≠ 17 by decide),
      Function.update_self])

theorem pass_s3 {mb K b N Kp : ℕ} {a : List (List Bool)} {t : Store 27}
    (h : PassIn mb K b N Kp a t) : run fmtY (pS2 mb K N Kp a t) = pS3 mb K b N Kp a t := by
  have hl3 := pass_len3 (pass_len h.len)
  have hb := fun i (hi : 16 ≤ Fin.val i) => h.blank i hi
  conv_lhs => rw [← pass_e2 a t]
  rw [run_fmtY (N := N) (b2 := 2 * b) _
      (fun x hx => h.regs x (List.mem_of_mem_drop (List.mem_of_mem_drop hx))) _ (pass_fp2 h)
      (by simp [pS2, pS1, fS, hb]) (by simp [pS2, pS1, fS, hb]) (by simp [pS2, pS1, fS, hb])
      (by simp [pS2, pS1, fS, h.uN]) (by simp [pS2, pS1, fS, h.uK])
      (by simp [pS2, pS1, fS, h.ub]) 0 (by rw [hl3, zero_add]), zero_add]
  rfl

theorem run_fmt_phases {mb K b N Kp : ℕ} {a : List (List Bool)} {t : Store 27}
    (h : PassIn mb K b N Kp a t) :
    run (.seq fmtO1 (.seq fmtO2 fmtY)) t = pS3 mb K b N Kp a t := by
  simp only [run_seq]
  rw [pass_s1 h, pass_s2 h, pass_s3 h]

/-- The store after the formatting phases. -/
theorem pS3_eq {mb K b N Kp : ℕ} {a : List (List Bool)} {t : Store 27}
    (h : PassIn mb K b N Kp a t) :
    pS3 mb K b N Kp a t = Function.update (Function.update (Function.update
      (Function.update t 15 []) 16 ((a.take ((mb + K) * N)).flatMap (fmtW Kp))) 17
      ((rowAt N a (mb + K)).flatMap (fmtW Kp))) 19
      (((a.drop ((mb + K) * N)).drop N).flatMap (fmtW Kp)) := by
  have hl := pass_len h.len
  have hl3 : ((a.drop ((mb + K) * N)).drop N).length = K * (2 * b * (N * 2)) := by
    rw [List.length_drop, List.length_drop, hl]
    rw [show (mb + K + 1 + 2 * K * (2 * b)) * N = (mb + K) * N + N + K * (2 * b * (N * 2)) by
      ring]
    omega
  have h1 : (((a.drop ((mb + K) * N)).drop N).drop (K * (2 * b * (N * 2)))).flatten = [] := by
    rw [List.drop_of_length_le hl3.le]; rfl
  have h2 : ((a.drop ((mb + K) * N)).drop N).take (K * (2 * b * (N * 2))) =
      (a.drop ((mb + K) * N)).drop N := List.take_of_length_le hl3.le
  have b16 := h.blank 16 (by simp)
  have b17 := h.blank 17 (by simp)
  have b19 := h.blank 19 (by simp)
  funext x
  simp only [pS3, pS2, pS1, fS, rowAt]
  rw [h1, h2]
  fin_cases x <;> simp [b16, b17, b19]

/-- **One pass.** -/
theorem run_onePass {mb K b N Kp : ℕ} {a : List (List Bool)} {t : Store 27}
    (h : PassIn mb K b N Kp a t) :
    run onePass t = Function.update (Function.update (Function.update (Function.update t 15 [])
      16 ((portW mb K b N Kp a).getD 0 [])) 17 ((portW mb K b N Kp a).getD 1 [])) 18
      ((portW mb K b N Kp a).getD 2 []) := by
  have hp := run_fmt_phases h
  simp only [run_seq] at hp
  have hl := pass_len h.len
  rw [onePass, run_seq, run_seq, run_seq, hp, pS3_eq h]
  have hb := fun i (hi : 16 ≤ Fin.val i) => h.blank i hi
  simp only [portW, List.getD_cons_zero, List.getD_cons_succ]
  rcases Nat.eq_zero_or_pos b with hb0 | hb1
  · subst hb0
    rw [run_trans_nil _ (by simpa using h.ub) (by simp [hb]) (by simp [hb])]
    have e : (hOrder mb K 0 N a).flatMap (fmtW Kp) = [] := by simp [hOrder]
    rw [e]
    funext x
    fin_cases x <;> simp [hb]
  · set bs := hBlocks N K Kp (mb + K) (2 * b) a
    have hbs : Blocks N Kp bs := blocks_hBlocks a hl h.hK (by omega)
    have hz : Function.update (Function.update (Function.update (Function.update t 15 []) 16
        ((a.take ((mb + K) * N)).flatMap (fmtW Kp))) 17
          ((rowAt N a (mb + K)).flatMap (fmtW Kp))) 19
          (((a.drop ((mb + K) * N)).drop N).flatMap (fmtW Kp)) =
        zS bs (Function.update (Function.update (Function.update t 15 []) 16
          ((a.take ((mb + K) * N)).flatMap (fmtW Kp))) 17
          ((rowAt N a (mb + K)).flatMap (fmtW Kp))) 0 [] := by
      simp only [zS, List.rotate_zero, bs, ← flatten_hBlocks a hl]
      funext x
      fin_cases x <;> simp [hb]
    rw [hz, run_trans bs hbs _ (K := K) ?_ [], colsW_eq bs (length_hBlocks _ _ _ _ _ _),
      ← hOrder_fmt]
    · funext x
      fin_cases x <;> simp [hb]
    · refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
        simp [hb, h.uN, h.uKp, h.ub, h.uK]

/-! ### Longest words and time of a pass -/

theorem length_flatten_regs {K : ℕ} : ∀ (l : List (List Bool)), (∀ x ∈ l, x.length = K) →
    l.flatten.length = l.length * K := length_flatten_const

/-- No word of a pass is longer than `M`, for `M ≥ R N Kp + 1` and `M` above every initial
word. -/
theorem maxLe_onePass {M mb K b N Kp : ℕ} {a : List (List Bool)} {t : Store 27}
    (h : PassIn mb K b N Kp a t) (hN1 : 1 ≤ N) (hL : LenLe M t)
    (hM : (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N * Kp + 1 ≤ M) :
    MaxLe M onePass t := by
  have hl := pass_len h.len
  have hl2 := pass_len2 hl
  have hl3 := pass_len3 hl
  have hb := fun i (hi : 16 ≤ Fin.val i) => h.blank i hi
  have hR : a.length * Kp + 1 ≤ M := by rw [h.len]; exact hM
  have hKp : Kp + 1 ≤ M := by
    have : Kp ≤ a.length * Kp := Nat.le_mul_of_pos_left _ (by
      rw [hl]; exact Nat.mul_pos (by omega) hN1)
    omega
  have hX : a.flatten.length ≤ M := h.x ▸ hL 15
  have hdrop := length_flatten_drop_le a
  have hX2 : (a.drop ((mb + K) * N)).flatten.length ≤ M := (hdrop _).trans hX
  have hX3 : ((a.drop ((mb + K) * N)).drop N).flatten.length ≤ M := by
    rw [List.drop_drop]; exact (hdrop _).trans hX
  have hle2 : (a.drop ((mb + K) * N)).length ≤ a.length := by simp
  have hle3 : ((a.drop ((mb + K) * N)).drop N).length ≤ a.length := by simp
  have hm2 := Nat.mul_le_mul_right Kp hle2
  have hm3 := Nat.mul_le_mul_right Kp hle3
  have hL1 : LenLe M (pS1 mb K N Kp a t) := lenLe_fS a t _ hL hX
    (by rw [hb 16 (by simp), List.length_nil, zero_add]; omega)
  have hL2 : LenLe M (pS2 mb K N Kp a t) := lenLe_fS _ _ _ hL1 hX2
    (by rw [pS1_ne a t (by decide) (by decide), hb 17 (by simp), List.length_nil, zero_add]; omega)
  have hL3 : LenLe M (pS3 mb K b N Kp a t) := lenLe_fS _ _ _ hL2 hX3
    (by rw [pS2_ne a t (by decide) (by decide) (by decide), hb 19 (by simp), List.length_nil,
      zero_add]; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← fS_zero (Kp := Kp) tgt16 a t h.x]
    exact maxLe_fmtO1 a h.regs t h.fp (hb 23 (by simp)) h.uN h.umk 0
      (by rw [hl, zero_add]; exact Nat.mul_le_mul_right _ (by omega)) hL hX
      (by rw [hb 16 (by simp), List.length_nil, zero_add]; omega) hKp
  · rw [pass_s1 h, ← pass_e1 a t]
    exact maxLe_fmtO2 (N := N) _ (fun x hx => h.regs x (List.mem_of_mem_drop hx)) _ (pass_fp1 h)
      (by simp [pS1, fS, h.uN]) 0
      (by rw [hl2, zero_add]; exact Nat.le_mul_of_pos_left _ (by omega)) hL1 hX2
      (by rw [pS1_ne a t (by decide) (by decide), hb 17 (by simp), List.length_nil, zero_add]
          omega) hKp
  · rw [pass_s1 h, pass_s2 h, ← pass_e2 a t]
    exact maxLe_fmtY (N := N) (b2 := 2 * b) _
      (fun x hx => h.regs x (List.mem_of_mem_drop (List.mem_of_mem_drop hx))) _ (pass_fp2 h)
      (by simp [pS2, pS1, fS, hb]) (by simp [pS2, pS1, fS, hb]) (by simp [pS2, pS1, fS, h.uN])
      (by simp [pS2, pS1, fS, h.uK]) (by simp [pS2, pS1, fS, h.ub]) 0 (by rw [hl3, zero_add])
      hL2 hX3 (by rw [pS2_ne a t (by decide) (by decide) (by decide), hb 19 (by simp),
          List.length_nil, zero_add]; omega) hKp
  · rw [pass_s1 h, pass_s2 h, pass_s3 h]
    rw [pS3_eq h] at hL3 ⊢
    rcases Nat.eq_zero_or_pos b with hb0 | hb1
    · subst hb0
      exact maxLe_trans_nil _ (by simpa using h.ub) (by simp [hb]) (by simp [hb]) hL3
    · set bs := hBlocks N K Kp (mb + K) (2 * b) a
      have hbs : Blocks N Kp bs := blocks_hBlocks a hl h.hK (by omega)
      have hfl : bs.flatten.length = 2 * K * (2 * b) * (N * Kp) := by
        rw [length_flatten_const _ hbs.2, length_hBlocks]
      have hz : Function.update (Function.update (Function.update (Function.update t 15 []) 16
          ((a.take ((mb + K) * N)).flatMap (fmtW Kp))) 17
            ((rowAt N a (mb + K)).flatMap (fmtW Kp))) 19
            (((a.drop ((mb + K) * N)).drop N).flatMap (fmtW Kp)) =
          zS bs (Function.update (Function.update (Function.update t 15 []) 16
            ((a.take ((mb + K) * N)).flatMap (fmtW Kp))) 17
            ((rowAt N a (mb + K)).flatMap (fmtW Kp))) 0 [] := by
        simp only [zS, List.rotate_zero, bs, ← flatten_hBlocks a hl]
        funext x
        fin_cases x <;> simp [hb]
      have hRR : (2 * K * (2 * b) + 1) * (N * Kp) + 1 ≤ M := by
        have : (2 * K * (2 * b) + 1) * (N * Kp) ≤ (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N * Kp := by
          rw [show (mb + K + 1 + K * (2 * b) + K * (2 * b)) * N * Kp =
            (mb + K + 1 + K * (2 * b) + K * (2 * b)) * (N * Kp) by ring]
          exact Nat.mul_le_mul_right _ (by nlinarith)
        omega
      rw [hz] at hL3 ⊢
      have hL4 : LenLe M (Function.update (Function.update (Function.update t 15 []) 16
          ((a.take ((mb + K) * N)).flatMap (fmtW Kp))) 17
          ((rowAt N a (mb + K)).flatMap (fmtW Kp))) := by
        intro i
        have h18 := hL3 i
        by_cases hi18 : i = 18
        · subst hi18; simp [hb]
        by_cases hi19 : i = 19
        · subst hi19; simp [hb]
        simpa [zS, Function.update_of_ne hi18, Function.update_of_ne hi19] using h18
      refine maxLe_trans (K := K) bs hbs (length_hBlocks _ _ _ _ _ _) _ ?_ [] hL4
        (by rw [hfl]; nlinarith) (by simp only [List.length_nil, zero_add]; rw [hfl]; nlinarith)
      refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
        simp [hb, h.uN, h.uKp, h.ub, h.uK]

theorem keepU_onePass : KeepU onePass := ⟨rfl, rfl⟩

/-- The primitive counts of a pass. -/
def pe₁ (mb K b N Kp : ℕ) : ℕ :=
  (1 + (mb + K) * (1 + (1 + N * (1 + fe₁ K Kp)))) + ((1 + N * (1 + fe₁ K Kp)) +
    ((1 + K * (1 + (1 + 2 * b * (1 + (1 + N * (1 + (fe₁ K Kp + fe₁ K Kp))))))) +
      te₁ N K Kp (2 * b)))
def pe₂ (mb K b N Kp : ℕ) : ℕ :=
  (1 + (2 + (mb + K) * (1 + (1 + (2 + N * (1 + fe₂ K Kp)))))) + ((1 + (2 + N * (1 + fe₂ K Kp))) +
    ((1 + (2 + K * (1 + (1 + (2 + 2 * b * (1 + (1 + (2 + N * (1 + (fe₂ K Kp + fe₂ K Kp)))))))))) +
      te₂ N K Kp (2 * b)))

theorem bnd_onePass (M : ℕ) {mb K b N Kp : ℕ} (s : Store 27)
    (hs : UQ N K Kp (mb + K) (2 * b) s) : Bnd M onePass s (pe₁ mb K b N Kp) (pe₂ mb K b N Kp) :=
  (bnd_fmtO1 M s hs).seq ((bnd_fmtO2 M _ (hs.run (p := fmtO1) ⟨rfl, rfl⟩)).seq ((bnd_fmtY M _
    ((hs.run (p := fmtO1) ⟨rfl, rfl⟩).run (p := fmtO2) ⟨rfl, rfl⟩)).seq (bnd_trans M _
    (((hs.run (p := fmtO1) ⟨rfl, rfl⟩).run (p := fmtO2) ⟨rfl, rfl⟩).run (p := fmtY)
      ⟨rfl, rfl⟩))))

end OutTM

end SigabaNeo.ComponentMachines.RingParser
