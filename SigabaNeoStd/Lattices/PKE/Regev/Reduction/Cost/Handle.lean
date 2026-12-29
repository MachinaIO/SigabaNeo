import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Cost.Own

/-!
# The cost of the reduction: the handler

The exact work of the handler `Red.handle` that replaces an oracle node of the adversary, in the
reduction's circuit `rcircuit C A kA a`: at most `P M`, a polynomial in a bound `M` on the constants
of the reduction, when the glue the adversary pays for the oracle node is at most `M`
(`Red.work_handle`).
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Lattices.PKE.Regev.Red

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost

open SigabaNeo.Circuit SigabaNeo.Program

/-- `M` bounds every constant of the reduction. -/
structure Bnd (C : Consts) (M : ℕ) : Prop where
  hκ : C.κ ≤ M
  hL : C.L ≤ M
  hQ : C.Q ≤ M
  hW : C.W ≤ M
  hV : C.V ≤ M
  hm : C.m ≤ M
  hn : C.n ≤ M
  hK : C.K ≤ M
  hmn : C.m * C.n ≤ M
  hPK : C.PK ≤ M
  hCT : C.CT ≤ M
  hLans : C.Lans ≤ M
  hNx : C.Nx ≤ M
  hZ : C.Z ≤ M
  h1 : 1 ≤ M

/-! ### Glue of rounds -/

/-- The round glue of one reference, in a loop over `i`. -/
def termE (impl : Implementation) (i : String) (κ : ℕ) (env : String → ℕ) (r : Ref) : ℕ :=
  (if r.idx.linearIn i then Size.times 2 (Size.times (r.idx.coef i) ((raw impl).widthOf r.buf))
   else Size.times ((raw impl).lengthOf r.buf) ((raw impl).widthOf r.buf)).eval κ env

theorem roundGlue_eval (impl : Implementation) (i : String) (n : Size) (b : Node) (κ : ℕ)
    (env : String → ℕ) :
    (roundGlue (raw impl) i n b).eval κ env = 1 + (b.refs.map (termE impl i κ env)).sum := by
  simp only [roundGlue, eval_sum, List.map_cons, List.map_map, List.sum_cons, eval_one']; rfl

/-! ### Exact work of nodes -/

theorem work_seq (impl : Implementation) (κ : ℕ) (ns : List Node) (env : String → ℕ) :
    exactWork impl κ (.seq ns) env = (ns.map fun n => exactWork impl κ n env).sum := by
  simp only [exactWork, exactWorkAll_eq]

theorem work_loop (impl : Implementation) (κ : ℕ) (i : String) (n : Size) (b : Node)
    (env : String → ℕ) :
    exactWork impl κ (.loop i n b) env = ((List.range (n.eval κ env)).map fun k =>
      exactWork impl κ b (bindVar env i k) + (roundGlue (raw impl) i n b).eval κ
        (bindVar env i k)).sum := rfl

theorem seq_le (impl : Implementation) (κ : ℕ) (env : String → ℕ) (ns : List Node) (U : ℕ)
    (h : ∀ n ∈ ns, exactWork impl κ n env ≤ U) : exactWork impl κ (.seq ns) env ≤ ns.length * U := by
  rw [work_seq]; exact sum_le_len_mul _ _ _ h

theorem loop_le (impl : Implementation) (κ : ℕ) (env : String → ℕ) (i : String) (n : Size)
    (b : Node) (U : ℕ)
    (h : ∀ k < n.eval κ env, exactWork impl κ b (bindVar env i k) +
      (roundGlue (raw impl) i n b).eval κ (bindVar env i k) ≤ U) :
    exactWork impl κ (.loop i n b) env ≤ n.eval κ env * U := by
  rw [work_loop]; exact sum_range_le _ _ _ h

/-- A call of the reduction's own code, with size arguments at most `M`. -/
macro "wk" : tactic => `(tactic| (first
  | with_reducible apply (wk_const hc_Const) | with_reducible apply wk_lt | with_reducible apply wk_eqw
  | with_reducible apply wk_keyeq | with_reducible apply wk_and | with_reducible apply wk_or
  | with_reducible apply (wk_andnot hc_AndNot) | with_reducible apply wk_mux | with_reducible apply wk_inc
  | with_reducible apply wk_unif | with_reducible apply wk_dec | with_reducible apply wk_tmv
  | with_reducible apply wk_md | with_reducible apply wk_unpack | with_reducible apply wk_parse
  | with_reducible apply (wk_lr hc_LR)) <;>
  (simp [Size.eval, bindVar] <;> omega))

theorem U_ge (M : ℕ) : 16 * (M + 1) ≤ Cs * (16 * (M + 1) ^ 8) := by
  have h1 : 1 ≤ Cs := one_le_Cs
  have : M + 1 ≤ (M + 1) ^ 8 := Nat.le_self_pow (by norm_num) _
  calc 16 * (M + 1) ≤ 1 * (16 * (M + 1) ^ 8) := by omega
    _ ≤ Cs * (16 * (M + 1) ^ 8) := Nat.mul_le_mul_right _ h1

section Handler

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (M : ℕ) (j : String)

theorem work_lookup (hM : Bnd C M) (κ : ℕ) (env : String → ℕ) :
    exactWork (rcircuit C A kA a) κ (lookup C j) env ≤
      6 * (M * (8 * (Cs * (16 * (M + 1) ^ 8)))) := by
  obtain ⟨hκ, hL, hQ, hW, hV, hm, hn, hK, hmn, hPK, hCT, hLans, hNx, hZ, h1⟩ := hM
  have hU := U_ge M
  have hU2 : Cs * (16 * (M + 1) ^ 8) ≤ M * (8 * (Cs * (16 * (M + 1) ^ 8))) := by
    have := Nat.mul_le_mul_right (8 * (Cs * (16 * (M + 1) ^ 8))) h1
    omega
  apply seq_le
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · refine le_trans (loop_le _ _ _ _ _ _ _ fun k hk => ?_) (Nat.mul_le_mul_right _ hQ)
    replace hk : k < C.Q := hk
    refine le_trans (Nat.add_le_add (seq_le _ _ _ _ (Cs * (16 * (M + 1) ^ 8)) ?_) le_rfl) ?_
    · intro n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wk
    · rw [roundGlue_eval]
      simp [Node.refs, Node.refsAll, termE, fr, frj, Index.linearIn, Index.coef, Size.mentions,
        Size.vars, Size.eval]
      omega
  · exact le_trans (by wk) hU2
  · exact le_trans (by wk) hU2
  · refine le_trans (loop_le _ _ _ _ _ _ _ fun k hk => ?_) (Nat.mul_le_mul_right _ hQ)
    replace hk : k < C.Q := hk
    refine le_trans (Nat.add_le_add (seq_le _ _ _ _ (Cs * (16 * (M + 1) ^ 8)) ?_) le_rfl) ?_
    · intro n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> wk
    · rw [roundGlue_eval]
      simp [Node.refs, Node.refsAll, termE, fr, frj, Index.linearIn, Index.coef, Size.mentions,
        Size.vars, Size.eval]
      omega
  · exact le_trans (by wk) hU2
  · exact le_trans (by wk) hU2

theorem work_challenge (hM : Bnd C M) (κ : ℕ) (env : String → ℕ) :
    exactWork (rcircuit C A kA a) κ (challenge C) env ≤ 7 * (Cs * (16 * (M + 1) ^ 8)) := by
  obtain ⟨hκ, hL, hQ, hW, hV, hm, hn, hK, hmn, hPK, hCT, hLans, hNx, hZ, h1⟩ := hM
  have hU := U_ge M
  apply seq_le
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  any_goals wk
  simp [exactWork, leafGlue, fr, Size.eval]
  omega

theorem work_clear (hM : Bnd C M) (κ : ℕ) (env : String → ℕ) :
    exactWork (rcircuit C A kA a) κ (clear C) env ≤ 18 * (Cs * (16 * (M + 1) ^ 8)) := by
  obtain ⟨hκ, hL, hQ, hW, hV, hm, hn, hK, hmn, hPK, hCT, hLans, hNx, hZ, h1⟩ := hM
  have hU := U_ge M
  have hMM : M * M ≤ (M + 1) ^ 8 := c2 (le_refl M) (le_refl M)
  have hc1 : 1 ≤ Cs := one_le_Cs
  have hnK : C.n * C.K ≤ M * M := Nat.mul_le_mul hn hK
  have h16 : 16 * (M + 1) ^ 8 ≤ Cs * (16 * (M + 1) ^ 8) := by
    exact le_trans (by omega) (Nat.mul_le_mul_right _ hc1)
  simp only [clear, scratch, cbuf, List.map_cons, List.map_nil]
  apply seq_le
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
  simp [exactWork, leafGlue, fr, Size.eval] <;> omega

/-- The bits of a region `(r, c, w)`. -/
def gq (κ : ℕ) (env : String → ℕ) (t : Ref × Size × Size) : ℕ :=
  t.2.1.eval κ env * t.2.2.eval κ env

/-- The exact work of reading the query from the regions `ins`, whose bits are at most `M`. -/
theorem work_readQuery (hM : Bnd C M) (κ : ℕ) (env : String → ℕ)
    (ins : List (Ref × Size × Size)) (hG : (ins.map (gq κ env)).sum ≤ M) :
    exactWork (rcircuit C A kA a) κ (readQuery C ins) env ≤ ins.length * (Cs * (16 * (M + 1) ^ 8)) := by
  have hL := hM.hL; have hW := hM.hW
  have hrest : ∀ rest : List (Ref × Size × Size), (∀ t ∈ rest, gq κ env t ≤ M) →
      ((rest.map fun (t : Ref × Size × Size) => Node.call oQR [t.2.1, t.2.2, cs 0, cs 0, cs C.L,
        cs C.W] [t.1, fr "r.k"] [fr "r.q", fr "r.k"]).map fun n =>
          exactWork (rcircuit C A kA a) κ n env).sum ≤ rest.length * (Cs * (16 * (M + 1) ^ 8)) := by
    intro rest hr
    rw [List.map_map]
    refine sum_le_len_mul _ _ rest fun t ht => ?_
    have := hr t ht
    exact (wk_qr hc_QR) (rcircuit C A kA a) κ env _ _ t.2.1 t.2.2 (cs 0) (cs 0) (cs C.L) (cs C.W) M
      (by simp only [gq] at this; simp only [Size.eval]; omega) (by simp only [Size.eval]; omega)
      (by simp only [Size.eval]; omega)
  match ins, hG with
  | [], _ => simp [readQuery, work_seq]
  | [t], hG =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, gq] at hG
    have h := (wk_qr hc_QR) (rcircuit C A kA a) κ env [t.1, fr "r.k"] [fr "r.q", fr "r.k"] t.2.1 t.2.2
      (cs 0) (cs 0) (cs C.L) (cs C.W) M (by simp only [Size.eval]; omega)
      (by simp only [Size.eval]; omega) (by simp only [Size.eval]; omega)
    simp only [readQuery, work_seq, List.drop, List.map_nil, List.nil_append, List.map_cons,
      List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil]
    exact le_trans h (by simp)
  | t :: t' :: rest, hG =>
    simp only [List.map_cons, List.sum_cons] at hG
    have h := (wk_qr hc_QR) (rcircuit C A kA a) κ env [t.1, t'.1] [fr "r.q", fr "r.k"] t.2.1 t.2.2
      t'.2.1 t'.2.2 (cs C.L) (cs C.W) M (by simp only [gq] at hG; omega)
      (by simp only [Size.eval]; omega) (by simp only [Size.eval]; omega)
    have hr := hrest rest fun t ht =>
      le_trans (List.le_sum_of_mem (List.mem_map_of_mem (f := gq κ env) ht)) (by omega)
    simp only [readQuery, work_seq, List.drop, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons]
    refine le_trans (Nat.add_le_add hr h) ?_
    have e : (rest.length + 1 + 1) * (Cs * (16 * (M + 1) ^ 8)) =
        rest.length * (Cs * (16 * (M + 1) ^ 8)) + Cs * (16 * (M + 1) ^ 8) +
          Cs * (16 * (M + 1) ^ 8) := by ring
    omega

/-- The exact work of writing the answer into the regions `outs`, whose bits are at most `M`. -/
theorem work_writeAnswer (hM : Bnd C M) (κ : ℕ) (env : String → ℕ)
    (outs : List (Ref × Size × Size)) (hG : ∀ t ∈ outs, gq κ env t ≤ M) (y : Ref) (len : ℕ)
    (hlen : len ≤ M) (k : Ref) :
    exactWork (rcircuit C A kA a) κ (writeAnswer C outs y len k) env ≤
      outs.length * (Cs * (16 * (M + 1) ^ 8)) := by
  have hW := hM.hW
  match outs, hG with
  | [], _ => simp [writeAnswer, work_seq]
  | t :: rest, hG =>
    have h := (wk_pw hc_PW) (rcircuit C A kA a) κ env [y, k] [t.1, fr "r.l"] t.2.1 t.2.2 (cs len) (cs C.W)
      M (hG t (by simp)) (by simp only [Size.eval]; omega) (by simp only [Size.eval]; omega)
    have hr : ((rest.map fun (t : Ref × Size × Size) => Node.call oLR [t.2.1, t.2.2, cs C.W]
        [fr "r.l"] [t.1]).map fun n => exactWork (rcircuit C A kA a) κ n env).sum ≤
        rest.length * (Cs * (16 * (M + 1) ^ 8)) := by
      rw [List.map_map]
      refine le_trans (sum_le_len_mul _ (Cs * (16 * (M + 1) ^ 8)) rest fun t ht => ?_) le_rfl
      exact (wk_lr hc_LR) _ _ _ _ _ _ _ _ _ (hG t (List.mem_cons_of_mem _ ht))
        (by simp only [Size.eval]; omega)
    simp only [writeAnswer, work_seq, List.map_cons, List.sum_cons, List.length_cons]
    refine le_trans (Nat.add_le_add h hr) ?_
    have e : (rest.length + 1) * (Cs * (16 * (M + 1) ^ 8)) =
        rest.length * (Cs * (16 * (M + 1) ^ 8)) + Cs * (16 * (M + 1) ^ 8) := by ring
    omega

theorem work_answer (hM : Bnd C M) (κ : ℕ) (env : String → ℕ) (i : ℕ)
    (outs : List (Ref × Size × Size)) (hG : ∀ t ∈ outs, gq κ env t ≤ M) :
    exactWork (rcircuit C A kA a) κ (answer C j i outs) env ≤
      6 * (M * (8 * (Cs * (16 * (M + 1) ^ 8)))) + 7 * (Cs * (16 * (M + 1) ^ 8)) +
        outs.length * (Cs * (16 * (M + 1) ^ 8)) := by
  unfold answer
  split
  · have h1 := work_lookup C A kA a M j hM κ env
    have h2 := work_writeAnswer C A kA a M hM κ env outs hG (fr "r.a") C.V hM.hV (fr "r.Vn")
    simp only [work_seq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  · have h2 := work_writeAnswer C A kA a M hM κ env outs hG (fr "r.pk") C.PK hM.hPK (fr "r.PKn")
    omega
  · have h1 := work_challenge C A kA a M hM κ env
    have h2 := work_writeAnswer C A kA a M hM κ env outs hG (fr "r.a") C.CT hM.hCT (fr "r.al")
    simp only [work_seq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  · have h2 := work_writeAnswer C A kA a M hM κ env outs hG (fr "r.a") 0 (Nat.zero_le _)
      (fr "r.zero")
    omega

/-- A region of the adversary as the handler receives it at the top level. -/
def topReg (A : Implementation) (rc : Ref × Size) : Ref × Size × Size :=
  (rc.1.prefixed ap, rc.2, wexp A rc.1.buf)

/-- The glue the adversary pays for a region. -/
def gA (A : Implementation) (κ : ℕ) (env : String → ℕ) (rc : Ref × Size) : ℕ :=
  rc.2.eval κ env * (wexp A rc.1.buf).eval κ env

theorem sum_gq (κ : ℕ) (env : String → ℕ) (l : List (Ref × Size)) :
    ((l.map (topReg A)).map (gq κ env)).sum = (l.map (gA A κ env)).sum := by
  simp only [List.map_map]; rfl

/-- The polynomial factor of the handler. -/
noncomputable def P (M : ℕ) : ℕ := 100 * ((M + 1) * (Cs * (16 * (M + 1) ^ 8)))

theorem one_le_P (M : ℕ) : 1 ≤ P M := by
  have h1 : 1 ≤ Cs := one_le_Cs
  have h2 := cY M
  have h3 : 1 ≤ Cs * (16 * (M + 1) ^ 8) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 : 1 ≤ (M + 1) * (Cs * (16 * (M + 1) ^ 8)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  simp only [P]; omega

/-- The handler of an oracle node whose regions hold at most `M` bits costs at most `P M` times
the cost of the oracle node. -/
theorem work_handle (hM : Bnd C M) (κ : ℕ) (env : String → ℕ) (o : String)
    (ins outs : List (Ref × Size)) (hR : ins.length + outs.length ≤ M)
    (hG : ((ins ++ outs).map (gA A κ env)).sum ≤ M) :
    exactWork (rcircuit C A kA a) κ (handle C j o (ins.map (topReg A)) (outs.map (topReg A))) env ≤
      P M * (1 + ((ins ++ outs).map (gA A κ env)).sum) := by
  have hP := one_le_P M
  have hle : P M ≤ P M * (1 + ((ins ++ outs).map (gA A κ env)).sum) :=
    Nat.le_mul_of_pos_right _ (by omega)
  refine le_trans ?_ hle
  simp only [List.map_append, List.sum_append] at hG
  unfold handle
  split
  · rename_i i _
    split
    · have h1 := work_readQuery C A kA a M hM κ env (ins.map (topReg A))
        (by rw [sum_gq]; omega)
      have h2 := work_answer C A kA a M j hM κ env i (outs.map (topReg A)) (fun t ht => by
        obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp ht
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := gA A κ env) hrc)
        simp only [gq, topReg, gA] at this ⊢; omega)
      have h3 := work_clear C A kA a M hM κ env
      simp only [work_seq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_map] at h1 h2 ⊢
      have hM1 := hM.h1
      have e5 : P M = 100 * ((M + 1) * (Cs * (16 * (M + 1) ^ 8))) := rfl
      generalize Cs * (16 * (M + 1) ^ 8) = U at *
      have e1 : ins.length * U + outs.length * U ≤ M * U := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have e6 : 6 * (M * (8 * U)) = 48 * (M * U) := by ring
      have e7 : (M + 1) * U = M * U + U := by ring
      omega
    · have h0 : exactWork (rcircuit C A kA a) κ (.oracle o [] []) env = 1 := by
        simp [exactWork, leafGlue, Size.sum, Size.eval]
      rw [h0]; omega
  · have h0 : exactWork (rcircuit C A kA a) κ (.oracle o [] []) env = 1 := by
      simp [exactWork, leafGlue, Size.sum, Size.eval]
    rw [h0]; omega

end Handler

end SigabaNeo.Lattices.PKE.Regev.Red
