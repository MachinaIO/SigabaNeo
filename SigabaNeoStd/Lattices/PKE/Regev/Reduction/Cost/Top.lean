import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Cost.Handle

/-!
# The cost of the reduction: the transformed body

The transformed body `top A (handle C (jv A)) n` of the adversary's expanded body `n` costs at
most `P M` times the cost of `n` in the adversary's circuit, when the cost of `n` is at most `M`
(`Red.work_top`): calls, copies,
selects, gathers and invokes cost the same; each oracle node becomes a handler of at most `P M`
times its cost (`Red.work_handle`); and the round glue of every loop of `A` is not larger, since
the handler's own references move only with the loop variable `jv A`, which is no loop variable
of `A` (`Red.refs_top`).
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Lattices.PKE.Regev.Red

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost

open SigabaNeo.Circuit SigabaNeo.Program

theorem own_fresh (C : Consts) (k : ℕ) : ∀ b ∈ ownBuffers C k, Fresh ap b.name := by
  simp [ownBuffers, scratch, cbuf, Fresh, ap]

theorem hosts_rcircuit (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) :
    HostsBuffers (rcircuit C A kA a) A ap := by
  intro b
  have h1 : (ownBuffers C C.κ).find? (fun x => x.name == ap ++ b) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simpa using (own_fresh C C.κ x hx).ne_append b
  have h2 : (A.buffers.map (Buffer.prefixed ap)).find? (fun x => x.name == ap ++ b) =
      (A.buffers.find? (fun x => x.name == b)).map (Buffer.prefixed ap) := by
    rw [List.find?_map]
    congr 1
    congr 1
    funext x
    simp [Buffer.prefixed, Function.comp, append_left_inj']
  simp only [Implementation.buffer?, rcircuit, List.find?_append, h1, h2, Option.none_or]

theorem hosts_raw (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) :
    HostsBuffers (raw (rcircuit C A kA a)) (raw A) ap := hosts_rcircuit C A kA a

/-! ### Round glue -/

section Refs

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (j : String)

theorem termE_prefixed (i : String) (κ : ℕ) (env : String → ℕ) (r : Ref) :
    termE (rcircuit C A kA a) i κ env (r.prefixed ap) = termE A i κ env r := by
  simp only [termE, Ref.prefixed, widthOf_prefixed (hosts_raw C A kA a) rfl,
    lengthOf_prefixed (hosts_raw C A kA a) rfl]

variable {C A kA a j}

/-- The round glue of a reference whose index has no term in `i`, with constant base and
coefficients, is zero. -/
theorem termE_own (impl : Implementation) (i : String) (κ : ℕ) (env : String → ℕ) (r : Ref)
    (hb : r.idx.base.vars = []) (ht : ∀ t ∈ r.idx.terms, t.1 ≠ i ∧ t.2.vars = []) :
    termE impl i κ env r = 0 := by
  have hl : r.idx.linearIn i = true := by
    simp only [Index.linearIn, Size.mentions, hb, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, List.all_eq_true]
    refine ⟨by simp, fun t ht' => by simp [(ht t ht').2]⟩
  have hc : r.idx.terms.filterMap (fun (u, c) => if u = i then some c else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro t ht'
    simp [(ht t ht').1]
  simp [termE, hl, Index.coef, hc, Size.sum, Size.eval]

variable (f : Ref → ℕ)

theorem refs_readQuery (ins : List (Ref × Size × Size)) (h0 : ∀ b, f (fr b) = 0) :
    ((readQuery C ins).refs.map f).sum = (ins.map fun t => f t.1).sum := by
  have hrest : ∀ rest : List (Ref × Size × Size),
      (((rest.map fun (t : Ref × Size × Size) => Node.call oQR [t.2.1, t.2.2, cs 0, cs 0, cs C.L,
        cs C.W] [t.1, fr "r.k"] [fr "r.q", fr "r.k"]).flatMap Node.refs).map f).sum =
        (rest.map fun t => f t.1).sum := by
    intro rest
    induction rest with
    | nil => simp
    | cons t rest ih => simp [Node.refs, ih, h0]
  match ins with
  | [] => simp [readQuery, Node.refs, refsAll_eq]
  | [t] => simp [readQuery, Node.refs, refsAll_eq, h0]
  | t :: t' :: rest =>
    have := hrest rest
    simp only [readQuery, Node.refs, refsAll_eq, List.drop, List.flatMap_append,
      List.map_append, List.sum_append] at this ⊢
    rw [this]
    simp [Node.refs, h0]
    omega

theorem refs_writeAnswer (outs : List (Ref × Size × Size)) (y : Ref) (len : ℕ) (k : Ref)
    (h0 : ∀ b, f (fr b) = 0) (hy : f y = 0) (hk : f k = 0) :
    ((writeAnswer C outs y len k).refs.map f).sum = (outs.map fun t => f t.1).sum := by
  match outs with
  | [] => simp [writeAnswer, Node.refs, refsAll_eq]
  | t :: rest =>
    have hrest : (((rest.map fun (t : Ref × Size × Size) => Node.call oLR [t.2.1, t.2.2, cs C.W]
        [fr "r.l"] [t.1]).flatMap Node.refs).map f).sum = (rest.map fun t => f t.1).sum := by
      induction rest with
      | nil => simp
      | cons t rest ih => simp [Node.refs, ih, h0]
    simp only [writeAnswer, Node.refs, refsAll_eq, List.flatMap_cons, List.map_append,
      List.sum_append] at hrest ⊢
    rw [hrest]
    simp [Node.refs, h0, hy, hk]

theorem refs_handle (h0 : ∀ b, f (fr b) = 0) (h1 : ∀ b k, f (frc b k) = 0)
    (h2 : ∀ b c, f (frj b j c) = 0) (o : String) (ins outs : List (Ref × Size × Size)) :
    ((handle C j o ins outs).refs.map f).sum ≤ ((ins ++ outs).map fun t => f t.1).sum := by
  unfold handle
  split
  · split
    · rename_i i _ _
      have hq := refs_readQuery (C := C) f ins h0
      have ha : ((answer C j i outs).refs.map f).sum = (outs.map fun t => f t.1).sum := by
        unfold answer
        split
        · have := refs_writeAnswer (C := C) f outs (fr "r.a") C.V (fr "r.Vn") h0 (h0 _) (h0 _)
          simp only [Node.refs, refsAll_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.map_append, List.sum_append] at this ⊢
          rw [this]
          simp [lookup, Node.refs, refsAll_eq, h0, h2]
        · exact refs_writeAnswer (C := C) f outs _ _ _ h0 (h0 _) (h0 _)
        · have := refs_writeAnswer (C := C) f outs (fr "r.a") C.CT (fr "r.al") h0 (h0 _) (h0 _)
          simp only [Node.refs, refsAll_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.map_append, List.sum_append] at this ⊢
          rw [this]
          simp [challenge, Node.refs, refsAll_eq, h0, h1]
        · exact refs_writeAnswer (C := C) f outs _ _ _ h0 (h0 _) (h0 _)
      have hc : ((clear C).refs.map f).sum = 0 := by
        simp [clear, scratch, cbuf, Node.refs, refsAll_eq, h0]
      simp only [Node.refs, refsAll_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.sum_append] at hq ha hc ⊢
      rw [hq, ha, hc]
      simp
    · simp [Node.refs]
  · simp [Node.refs]

end Refs

/-! ### The transformed body -/

section Top

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

/-- The transformation at the top level, as `Node.xf`. -/
abbrev xt : Node → Node := Node.xf A (handle C (jv A)) (wexp A) (wexp A)

theorem oracle_regs (l : List (Ref × Size)) :
    (l.map fun (r, c) => (r.prefixed ap, c, wexp A r.buf)) = l.map (topReg A) := by
  refine List.map_congr_left fun rc _ => ?_
  obtain ⟨r, c⟩ := rc
  rfl

theorem sum_map_prefixed (i : String) (κ : ℕ) (env : String → ℕ) (l : List Ref) :
    ((l.map (Ref.prefixed ap)).map (termE (rcircuit C A kA a) i κ env)).sum =
      (l.map (termE A i κ env)).sum := by
  simp [Function.comp_def, termE_prefixed]

mutual
theorem refs_top (i : String) (hi : i ≠ jv A) (κ : ℕ) (env : String → ℕ) :
    ∀ n : Node, ((xt C A n).refs.map (termE (rcircuit C A kA a) i κ env)).sum ≤
      (n.refs.map (termE A i κ env)).sum
  | .call op ps ins outs => by
    simp only [xt, Node.xf, Node.refs, ← List.map_append, sum_map_prefixed]; exact le_rfl
  | .seq ns => by
    simp only [xt, Node.xf, Node.refs]; exact refsAll_top i hi κ env ns
  | .parallel _ _ b => by simp only [xt, Node.xf, Node.refs]; exact refs_top i hi κ env b
  | .loop _ _ b => by simp only [xt, Node.xf, Node.refs]; exact refs_top i hi κ env b
  | .until _ _ s b => by
    have := refs_top i hi κ env b
    simp only [xt, Node.xf, Node.refs, List.map_cons, List.sum_cons, termE_prefixed] at this ⊢
    omega
  | .copy d s c => by
    simp [xt, Node.xf, Node.refs, termE_prefixed]
  | .select d c x y => by
    simp [xt, Node.xf, Node.refs, termE_prefixed]
  | .gather d buf x => by
    simp [xt, Node.xf, Node.refs, termE_prefixed]
  | .invoke s sz bufs => by simp [xt, Node.xf, Node.refs]
  | .oracle o ins outs => by
    simp only [xt, Node.xf, oracle_regs]
    refine le_trans (refs_handle (termE (rcircuit C A kA a) i κ env)
      (fun b => termE_own _ _ _ _ _ rfl (by simp [fr]))
      (fun b k => termE_own _ _ _ _ _ (by simp [frc, Size.vars]) (by simp [frc]))
      (fun b c => termE_own _ _ _ _ _ rfl (by simp [frj, Size.vars, Ne.symm hi]))
      o _ _) (le_of_eq ?_)
    simp [Node.refs, topReg, Function.comp_def, termE_prefixed]
theorem refsAll_top (i : String) (hi : i ≠ jv A) (κ : ℕ) (env : String → ℕ) :
    ∀ ns : List Node,
      ((Node.refsAll (Node.xfAll A (handle C (jv A)) (wexp A) (wexp A) ns)).map
        (termE (rcircuit C A kA a) i κ env)).sum ≤ ((Node.refsAll ns).map (termE A i κ env)).sum
  | [] => by simp [Node.xfAll, Node.refsAll]
  | n :: ns => by
    have h1 := refs_top i hi κ env n
    have h2 := refsAll_top i hi κ env ns
    simp only [Node.xfAll, Node.refsAll, List.map_append, List.sum_append, xt] at h1 h2 ⊢
    omega
end

theorem roundGlue_top (i : String) (hi : i ≠ jv A) (n : Size) (b : Node) (κ : ℕ)
    (env : String → ℕ) :
    (roundGlue (raw (rcircuit C A kA a)) i n (xt C A b)).eval κ env ≤
      (roundGlue (raw A) i n b).eval κ env := by
  rw [roundGlue_eval, roundGlue_eval]
  have := refs_top C A kA a i hi κ env b
  omega

theorem work_oracleA (κ : ℕ) (env : String → ℕ) (o : String) (ins outs : List (Ref × Size)) :
    exactWork A κ (.oracle o ins outs) env = 1 + ((ins ++ outs).map (gA A κ env)).sum := by
  simp only [exactWork, leafGlue, eval_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun rc _ => ?_
  obtain ⟨r, c⟩ := rc
  simp only [Function.comp_apply, eval_times, raw_resolve, gA]
  rfl

theorem work_prefixed_leaf (κ : ℕ) (env : String → ℕ) (n : Node) :
    exactWork (rcircuit C A kA a) κ (n.prefixed ap id) env = exactWork A κ n env :=
  exactWork_prefixed id (hosts_rcircuit C A kA a) rfl κ n env

theorem le_of_sum {α : Type} {f : α → ℕ} {l : List α} {x : α} {M : ℕ} (hx : x ∈ l)
    (h : (l.map f).sum ≤ M) : f x ≤ M :=
  le_trans (List.le_sum_of_mem (List.mem_map_of_mem hx)) h

mutual
/-- The transformed body costs at most `P M` times the adversary's body, when the adversary's
body costs at most `M`. -/
theorem work_top (M D : ℕ) (hM : Bnd C M) (hD : D ≤ M) (κ : ℕ) :
    ∀ (n : Node) (env : String → ℕ), OracleXf.Cost.Inv (Short A) D n → exactWork A κ n env ≤ M →
      exactWork (rcircuit C A kA a) κ (xt C A n) env ≤ P M * exactWork A κ n env
  | .call op ps ins outs, env, _, _ => by
    have h : exactWork (rcircuit C A kA a) κ (xt C A (.call op ps ins outs)) env =
        exactWork A κ (.call op ps ins outs) env := by
      simp only [xt, Node.xf, work_call, callGlue_eval]
    rw [h]; exact self_le_mul (one_le_P M)
  | .seq ns, env, h, hT => by
    simp only [xt, Node.xf, exactWork, OracleXf.Cost.Inv] at h hT ⊢
    exact workAll_top M D hM hD κ ns env h hT
  | .parallel i n b, env, h, hT => by
    simp only [OracleXf.Cost.Inv] at h
    have hi : i ≠ jv A := (ne_of_short h.1 (jv_long A)).symm
    simp only [exactWork] at hT
    simp only [xt, Node.xf, exactWork]
    refine sum_map_le_mul _ _ _ _ fun k hk => ?_
    have h3 := le_of_sum hk hT
    exact add_le_mul_add (work_top M D hM hD κ b _ h.2 (le_trans (Nat.le_add_right _ _) h3))
      (le_trans (roundGlue_top C A kA a i hi n b κ _) (self_le_mul (one_le_P M)))
  | .loop i n b, env, h, hT => by
    simp only [OracleXf.Cost.Inv] at h
    have hi : i ≠ jv A := (ne_of_short h.1 (jv_long A)).symm
    simp only [exactWork] at hT
    simp only [xt, Node.xf, exactWork]
    refine sum_map_le_mul _ _ _ _ fun k hk => ?_
    have h3 := le_of_sum hk hT
    exact add_le_mul_add (work_top M D hM hD κ b _ h.2 (le_trans (Nat.le_add_right _ _) h3))
      (le_trans (roundGlue_top C A kA a i hi n b κ _) (self_le_mul (one_le_P M)))
  | .until i m s b, env, h, hT => by
    simp only [OracleXf.Cost.Inv] at h
    have hi : i ≠ jv A := (ne_of_short h.1 (jv_long A)).symm
    simp only [exactWork] at hT
    simp only [xt, Node.xf, exactWork]
    refine sum_map_le_mul _ _ _ _ fun k hk => ?_
    have h3 := le_of_sum hk hT
    exact add_le_mul_add (work_top M D hM hD κ b _ h.2 (le_trans (Nat.le_add_right _ _) h3))
      (le_trans (roundGlue_top C A kA a i hi m (.seq [b, .copy s s 1]) κ _)
        (self_le_mul (one_le_P M)))
  | .copy d s c, env, _, _ => by
    rw [show xt C A (.copy d s c) = (Node.copy d s c).prefixed ap id from rfl, work_prefixed_leaf]
    exact self_le_mul (one_le_P M)
  | .select d c x y, env, _, _ => by
    rw [show xt C A (.select d c x y) = (Node.select d c x y).prefixed ap id from rfl,
      work_prefixed_leaf]
    exact self_le_mul (one_le_P M)
  | .gather d buf x, env, _, _ => by
    rw [show xt C A (.gather d buf x) = (Node.gather d buf x).prefixed ap id from rfl,
      work_prefixed_leaf]
    exact self_le_mul (one_le_P M)
  | .invoke s sz bufs, env, _, _ => by
    have h : exactWork (rcircuit C A kA a) κ (xt C A (.invoke s sz bufs)) env =
        exactWork A κ (.invoke s sz bufs) env := by
      simp [xt, Node.xf, exactWork, leafGlue]
    rw [h]; exact self_le_mul (one_le_P M)
  | .oracle o ins outs, env, h, hT => by
    simp only [OracleXf.Cost.Inv] at h
    simp only [xt, Node.xf, oracle_regs]
    rw [work_oracleA] at hT ⊢
    exact work_handle C A kA a M (jv A) hM κ env o ins outs (by omega) (by omega)
theorem workAll_top (M D : ℕ) (hM : Bnd C M) (hD : D ≤ M) (κ : ℕ) :
    ∀ (ns : List Node) (env : String → ℕ), InvAll (Short A) D ns → exactWorkAll A κ ns env ≤ M →
      exactWorkAll (rcircuit C A kA a) κ (Node.xfAll A (handle C (jv A)) (wexp A) (wexp A) ns) env ≤
        P M * exactWorkAll A κ ns env
  | [], _, _, _ => by simp [Node.xfAll, exactWorkAll]
  | n :: ns, env, h, hT => by
    simp only [InvAll] at h
    simp only [exactWorkAll] at hT
    simp only [Node.xfAll, exactWorkAll]
    exact add_le_mul_add (work_top M D hM hD κ n env h.1 (by omega))
      (workAll_top M D hM hD κ ns env h.2 (by omega))
end

end Top

end SigabaNeo.Lattices.PKE.Regev.Red
