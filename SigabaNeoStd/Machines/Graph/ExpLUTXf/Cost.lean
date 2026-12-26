import SigabaNeoStd.Machines.Graph.ExpLUTXf.CostBase

/-!
# Costs of the oracle transformation

The cost of a host graph `H` that runs an adversary's graph `A` through the transformation
`SigabaNeo.Graph.OracleXf` with a replacement `R`, as in the cost proof of the Regev reduction
(`SigabaNeoStd.Examples.Regev.ReductionCostBound{Top,Desc,Graph}`), for any `R`.

**Exact work** (`Cost.work_top`). Let `H` host the buffers of `A` under the prefix `ap` and have
the named sizes of `A`. Every node of `A` keeps its cost under `top A R`, except that an oracle
node becomes `R o ins outs`. Two requirements on `R` bound the rest:

* `Cost.WorkOK`: at the top level, the replacement of an oracle node with at most `D` regions
  whose glue `Σ count · width` is at most `M` costs at most `P` times the oracle node
  (`1 + glue`, `Cost.work_oracleA`). The glue is what the adversary pays, so a cost polynomial
  in `count · width` and in the constants of the host fits; bare `count` or `width` does not,
  since the other factor can be `0`.
* `Cost.RefsOK S`: for every loop variable `i` with `S i`, the round glue `termE` of the
  references of `R o ins outs` is at most that of the region references `ins`, `outs`. It holds
  when every other reference of `R` has an index free of every variable with `S` (then its
  `termE` is `0`): the replacement's own loops must use variables outside `S`, such as `jv A` or
  other names longer than `pre A`. A replacement whose own references move with a short variable
  `i` is charged in every round of every loop of `A` over `i`, once per oracle node in its
  body, including the nodes that never run; the subgraphs of `A` can make those exponentially
  many, so no polynomial bound holds without this requirement.

Then the transformed expanded body costs at most `P` times the adversary's body, when the latter
costs at most `M` and satisfies `Inv S D` (`Cost.inv_body`: `S = Short A`, `D = descLen A`).

**Description length** (`Cost.descLen_host`, `Cost.len_top`). If every replacement has
`nodeLen (R o ins outs) ≤ K · (1 + o.length + Σ rl)` (`Cost.LenOK`, `rl` the description of a
region triple), then `top A R n` is at most `5 (K + 1) (descLen A + 1)²` times longer than `n`,
and a host with buffers `own ++ A.buffers.map (Buffer.prefixed ap)`, the transformed subgraphs
of `A` and the named sizes of `A` has
`descLen H ≤ buffersLen own + algorithmsLen H.algorithms + 20 (K + 1) (descLen A + 1)³`.
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Graph.OracleXf.Cost

open SigabaNeo.Graph SigabaNeo.Program

@[simp] theorem a_length : "a".length = 1 := rfl

@[simp] theorem ap_length : ap.length = 1 := rfl

/-! ### Glue of rounds and of oracle nodes -/

/-- The round glue of one reference, in a loop over `i`. -/
def termE (impl : Implementation) (i : String) (κ : ℕ) (env : String → ℕ) (r : Ref) : ℕ :=
  (if r.idx.linearIn i then Size.times 2 (Size.times (r.idx.coef i) ((raw impl).widthOf r.buf))
   else Size.times ((raw impl).lengthOf r.buf) ((raw impl).widthOf r.buf)).eval κ env

theorem roundGlue_eval (impl : Implementation) (i : String) (n : Size) (b : Node) (κ : ℕ)
    (env : String → ℕ) :
    (roundGlue (raw impl) i n b).eval κ env = 1 + (b.refs.map (termE impl i κ env)).sum := by
  simp only [roundGlue, eval_sum, List.map_cons, List.map_map, List.sum_cons, eval_one']; rfl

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

/-- The round glue of a reference whose index does not mention `i` (neither in the base, nor as a
term variable, nor in a coefficient) is zero. -/
theorem termE_fresh (impl : Implementation) (i : String) (κ : ℕ) (env : String → ℕ) (r : Ref)
    (hb : i ∉ r.idx.base.vars) (ht : ∀ t ∈ r.idx.terms, t.1 ≠ i ∧ i ∉ t.2.vars) :
    termE impl i κ env r = 0 := by
  have hl : r.idx.linearIn i = true := by
    simp only [Index.linearIn, Size.mentions, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, List.all_eq_true]
    refine ⟨by simpa using hb, fun t ht' => by simpa using (ht t ht').2⟩
  have hc : r.idx.terms.filterMap (fun (u, c) => if u = i then some c else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro t ht'
    simp [(ht t ht').1]
  simp [termE, hl, Index.coef, hc, Size.sum, Size.eval]

/-- A region of the adversary as the replacement receives it at the top level. -/
def topReg (A : Implementation) (rc : Ref × Size) : Ref × Size × Size :=
  (rc.1.prefixed ap, rc.2, wexp A rc.1.buf)

/-- The glue the adversary pays for a region: count times width. -/
def gA (A : Implementation) (κ : ℕ) (env : String → ℕ) (rc : Ref × Size) : ℕ :=
  rc.2.eval κ env * (wexp A rc.1.buf).eval κ env

/-- The bits of a region triple `(r, c, w)`. -/
def gq (κ : ℕ) (env : String → ℕ) (t : Ref × Size × Size) : ℕ :=
  t.2.1.eval κ env * t.2.2.eval κ env

theorem sum_gq (A : Implementation) (κ : ℕ) (env : String → ℕ) (l : List (Ref × Size)) :
    ((l.map (topReg A)).map (gq κ env)).sum = (l.map (gA A κ env)).sum := by
  simp only [List.map_map]; rfl

/-- An oracle node of the adversary costs `1` plus the glue of its regions. -/
theorem work_oracleA (A : Implementation) (κ : ℕ) (env : String → ℕ) (o : String)
    (ins outs : List (Ref × Size)) :
    exactWork A κ (.oracle o ins outs) env = 1 + ((ins ++ outs).map (gA A κ env)).sum := by
  simp only [exactWork, leafGlue, eval_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun rc _ => ?_
  obtain ⟨r, c⟩ := rc
  simp only [Function.comp_apply, eval_times, raw_resolve, gA]
  rfl

/-! ### The requirements on the replacement -/

section Req

variable (A : Implementation)
  (R : String → List (Ref × Size × Size) → List (Ref × Size × Size) → Node) (H : Implementation)

/-- **Round glue.** For every loop variable `i` with `S i`, the references of a replacement move
with `i` at most as the region references do. -/
def RefsOK (S : String → Prop) : Prop :=
  ∀ i, S i → ∀ (κ : ℕ) (env : String → ℕ) (o : String) (ins outs : List (Ref × Size × Size)),
    ((R o ins outs).refs.map (termE H i κ env)).sum ≤
      ((ins ++ outs).map fun t => termE H i κ env t.1).sum

/-- **Exact work.** At the top level, the replacement of an oracle node with at most `D` regions
and glue at most `M` costs at most `P` times the oracle node. -/
def WorkOK (κ D M P : ℕ) : Prop :=
  ∀ (env : String → ℕ) (o : String) (ins outs : List (Ref × Size)),
    ins.length + outs.length ≤ D → ((ins ++ outs).map (gA A κ env)).sum ≤ M →
    exactWork H κ (R o (ins.map (topReg A)) (outs.map (topReg A))) env ≤
      P * (1 + ((ins ++ outs).map (gA A κ env)).sum)

/-- The description of a region triple. -/
def rl (t : Ref × Size × Size) : ℕ := refLen t.1 + sizeLen t.2.1 + sizeLen t.2.2

/-- **Description length.** A replacement is at most `K` times longer than its oracle name and
the descriptions of its regions. -/
def LenOK (K : ℕ) : Prop :=
  ∀ (o : String) (ins outs : List (Ref × Size × Size)),
    nodeLen (R o ins outs) ≤ K * (1 + o.length + ((ins ++ outs).map rl).sum)

end Req

/-! ### Exact work -/

section Work

variable (A : Implementation)
  (R : String → List (Ref × Size × Size) → List (Ref × Size × Size) → Node) (H : Implementation)

/-- The transformation at the top level, as `Node.xf`. -/
abbrev xt : Node → Node := Node.xf A R (wexp A) (wexp A)

variable {A H}

theorem termE_prefixed (hH : HostsBuffers H A ap) (i : String) (κ : ℕ) (env : String → ℕ)
    (r : Ref) : termE H i κ env (r.prefixed ap) = termE A i κ env r := by
  have hR : HostsBuffers (raw H) (raw A) ap := hH
  simp only [termE, Ref.prefixed, widthOf_prefixed hR rfl, lengthOf_prefixed hR rfl]

theorem oracle_regs (l : List (Ref × Size)) :
    (l.map fun (r, c) => (r.prefixed ap, c, wexp A r.buf)) = l.map (topReg A) := by
  refine List.map_congr_left fun rc _ => ?_
  obtain ⟨r, c⟩ := rc
  rfl

theorem sum_map_prefixed (hH : HostsBuffers H A ap) (i : String) (κ : ℕ) (env : String → ℕ)
    (l : List Ref) :
    ((l.map (Ref.prefixed ap)).map (termE H i κ env)).sum = (l.map (termE A i κ env)).sum := by
  simp [Function.comp_def, termE_prefixed hH]

variable {R} {S : String → Prop}

mutual
theorem refs_top (hH : HostsBuffers H A ap) (hRef : RefsOK R H S) (i : String) (hi : S i)
    (κ : ℕ) (env : String → ℕ) :
    ∀ n : Node, ((xt A R n).refs.map (termE H i κ env)).sum ≤ (n.refs.map (termE A i κ env)).sum
  | .call op ps ins outs => by
    simp only [xt, Node.xf, Node.refs, ← List.map_append, sum_map_prefixed hH]; exact le_rfl
  | .seq ns => by
    simp only [xt, Node.xf, Node.refs]; exact refsAll_top hH hRef i hi κ env ns
  | .parallel _ _ b => by
    simp only [xt, Node.xf, Node.refs]; exact refs_top hH hRef i hi κ env b
  | .loop _ _ b => by simp only [xt, Node.xf, Node.refs]; exact refs_top hH hRef i hi κ env b
  | .until _ _ s b => by
    have := refs_top hH hRef i hi κ env b
    simp only [xt, Node.xf, Node.refs, List.map_cons, List.sum_cons, termE_prefixed hH]
      at this ⊢
    omega
  | .copy d s c => by
    simp [xt, Node.xf, Node.refs, termE_prefixed hH]
  | .select d c x y => by
    simp [xt, Node.xf, Node.refs, termE_prefixed hH]
  | .gather d buf x => by
    simp [xt, Node.xf, Node.refs, termE_prefixed hH]
  | .invoke s sz bufs => by simp [xt, Node.xf, Node.refs]
  | .oracle o ins outs => by
    simp only [xt, Node.xf]
    refine le_trans (hRef i hi κ env o _ _) (le_of_eq ?_)
    simp [Node.refs, Function.comp_def, termE_prefixed hH]
theorem refsAll_top (hH : HostsBuffers H A ap) (hRef : RefsOK R H S) (i : String) (hi : S i)
    (κ : ℕ) (env : String → ℕ) :
    ∀ ns : List Node,
      ((Node.refsAll (Node.xfAll A R (wexp A) (wexp A) ns)).map (termE H i κ env)).sum ≤
        ((Node.refsAll ns).map (termE A i κ env)).sum
  | [] => by simp [Node.xfAll, Node.refsAll]
  | n :: ns => by
    have h1 := refs_top hH hRef i hi κ env n
    have h2 := refsAll_top hH hRef i hi κ env ns
    simp only [Node.xfAll, Node.refsAll, List.map_append, List.sum_append, xt] at h1 h2 ⊢
    omega
end

theorem roundGlue_top (hH : HostsBuffers H A ap) (hRef : RefsOK R H S) (i : String) (hi : S i)
    (n : Size) (b : Node) (κ : ℕ) (env : String → ℕ) :
    (roundGlue (raw H) i n (xt A R b)).eval κ env ≤ (roundGlue (raw A) i n b).eval κ env := by
  rw [roundGlue_eval, roundGlue_eval]
  have := refs_top hH hRef i hi κ env b
  omega

theorem le_of_sum {α : Type} {f : α → ℕ} {l : List α} {x : α} {M : ℕ} (hx : x ∈ l)
    (h : (l.map f).sum ≤ M) : f x ≤ M :=
  le_trans (List.le_sum_of_mem (List.mem_map_of_mem hx)) h

mutual
/-- **The transformed body costs at most `P` times the adversary's body**, when the adversary's
body costs at most `M`, its loop variables satisfy `S` and its oracle nodes have at most `D`
regions. -/
theorem work_top (hH : HostsBuffers H A ap) (hs : H.sizes = A.sizes) {κ D M P : ℕ}
    (hP : 1 ≤ P) (hRef : RefsOK R H S) (hW : WorkOK A R H κ D M P) :
    ∀ (n : Node) (env : String → ℕ), Inv S D n → exactWork A κ n env ≤ M →
      exactWork H κ (top A R n) env ≤ P * exactWork A κ n env
  | .call op ps ins outs, env, _, _ => by
    rw [show top A R (.call op ps ins outs) = (Node.call op ps ins outs).prefixed ap id from rfl,
      exactWork_prefixed id hH hs]
    exact self_le_mul hP
  | .seq ns, env, h, hT => by
    simp only [top, Node.xf, exactWork, Inv] at h hT ⊢
    exact workAll_top hH hs hP hRef hW ns env h hT
  | .parallel i n b, env, h, hT => by
    simp only [Inv] at h
    simp only [exactWork] at hT
    simp only [top, Node.xf, exactWork]
    refine sum_map_le_mul _ _ _ _ fun k hk => ?_
    have h3 := le_of_sum hk hT
    exact add_le_mul_add (work_top hH hs hP hRef hW b _ h.2 (le_trans (Nat.le_add_right _ _) h3))
      (le_trans (roundGlue_top hH hRef i h.1 n b κ _) (self_le_mul hP))
  | .loop i n b, env, h, hT => by
    simp only [Inv] at h
    simp only [exactWork] at hT
    simp only [top, Node.xf, exactWork]
    refine sum_map_le_mul _ _ _ _ fun k hk => ?_
    have h3 := le_of_sum hk hT
    exact add_le_mul_add (work_top hH hs hP hRef hW b _ h.2 (le_trans (Nat.le_add_right _ _) h3))
      (le_trans (roundGlue_top hH hRef i h.1 n b κ _) (self_le_mul hP))
  | .until i m s b, env, h, hT => by
    simp only [Inv] at h
    simp only [exactWork] at hT
    simp only [top, Node.xf, exactWork]
    refine sum_map_le_mul _ _ _ _ fun k hk => ?_
    have h3 := le_of_sum hk hT
    exact add_le_mul_add (work_top hH hs hP hRef hW b _ h.2 (le_trans (Nat.le_add_right _ _) h3))
      (le_trans (roundGlue_top hH hRef i h.1 m (.seq [b, .copy s s 1]) κ _) (self_le_mul hP))
  | .copy d s c, env, _, _ => by
    rw [show top A R (.copy d s c) = (Node.copy d s c).prefixed ap id from rfl,
      exactWork_prefixed id hH hs]
    exact self_le_mul hP
  | .select d c x y, env, _, _ => by
    rw [show top A R (.select d c x y) = (Node.select d c x y).prefixed ap id from rfl,
      exactWork_prefixed id hH hs]
    exact self_le_mul hP
  | .gather d buf x, env, _, _ => by
    rw [show top A R (.gather d buf x) = (Node.gather d buf x).prefixed ap id from rfl,
      exactWork_prefixed id hH hs]
    exact self_le_mul hP
  | .invoke s sz bufs, env, _, _ => by
    have h : exactWork H κ (top A R (.invoke s sz bufs)) env =
        exactWork A κ (.invoke s sz bufs) env := by
      simp [top, Node.xf, exactWork, leafGlue]
    rw [h]; exact self_le_mul hP
  | .oracle o ins outs, env, h, hT => by
    simp only [Inv] at h
    simp only [top, Node.xf, oracle_regs]
    rw [work_oracleA] at hT ⊢
    exact hW env o ins outs h (by omega)
theorem workAll_top (hH : HostsBuffers H A ap) (hs : H.sizes = A.sizes) {κ D M P : ℕ}
    (hP : 1 ≤ P) (hRef : RefsOK R H S) (hW : WorkOK A R H κ D M P) :
    ∀ (ns : List Node) (env : String → ℕ), InvAll S D ns → exactWorkAll A κ ns env ≤ M →
      exactWorkAll H κ (Node.xfAll A R (wexp A) (wexp A) ns) env ≤
        P * exactWorkAll A κ ns env
  | [], _, _, _ => by simp [Node.xfAll, exactWorkAll]
  | n :: ns, env, h, hT => by
    simp only [InvAll] at h
    simp only [exactWorkAll] at hT
    simp only [Node.xfAll, exactWorkAll]
    exact add_le_mul_add (work_top hH hs hP hRef hW n env h.1 (by omega))
      (workAll_top hH hs hP hRef hW ns env h.2 (by omega))
end

end Work

/-! ### Description length of transformed nodes -/

/-- The growth factor of the description under `Node.xf`, when a replacement is at most `K` times
its oracle node, the adversary's description is at most `D` and every width introduced has a
description of at most `H`. -/
def Fx (K D H : ℕ) : ℕ := K * (H + 2) + 2 * D * H + 2

theorem two_le_Fx (K D H : ℕ) : 2 ≤ Fx K D H := by simp only [Fx]; omega

section Desc

variable (A : Implementation)
  (R : String → List (Ref × Size × Size) → List (Ref × Size × Size) → Node) (K D H : ℕ)
  (ctxL : String → Size)

theorem regs_len (ctx : String → Size) (l : List (Ref × Size))
    (h : ∀ rc ∈ l, sizeLen (ctx rc.1.buf) ≤ H) :
    ((l.map fun (r, c) => (r.prefixed ap, c, ctx r.buf)).map rl).sum ≤
      (H + 2) * (l.map fun rc => refLen rc.1 + sizeLen rc.2).sum := by
  rw [List.map_map]
  refine sum_map_le_mul _ _ _ l fun rc hrc => ?_
  obtain ⟨r, c⟩ := rc
  have h1 := h (r, c) hrc
  have h2 := one_le_refLen r
  simp only [Function.comp_apply, rl, refLen_prefixed] at h1 ⊢
  have : ap.length = 1 := rfl
  rw [this]
  generalize refLen r = a at *
  generalize sizeLen c = b at *
  generalize sizeLen (ctx r.buf) = w at *
  nlinarith

theorem len_prefixed (n : Node) : nodeLen (n.prefixed ap id) ≤ 2 * nodeLen n := by
  have := nodeLen_prefixed_le ap id 0 (fun o => by simp) n
  simpa [ap, a_length] using this

theorem wbArgs_len (ctx : String → Size) (s : String) (bufs : List String)
    (hc : ∀ b ∈ bufs, sizeLen (ctx b) ≤ H) (hL : ∀ x ∈ GN A, sizeLen (ctxL x) ≤ H) :
    ((wbArgs A ctx ctxL s bufs).map sizeLen).sum ≤ descLen A * H := by
  unfold wbArgs
  split
  · rename_i g hg
    have hgA := List.mem_of_find?_eq_some hg
    refine le_trans (sum_le_len_mul _ H _ fun e he => ?_) ?_
    · simp only [List.mem_map] at he
      obtain ⟨⟨x, i⟩, hxi, rfl⟩ := he
      cases hb : bufs[i]? with
      | some b => simpa [hb] using hc b (List.mem_of_getElem? hb)
      | none =>
        simp only [hb, Option.map_none, Option.getD_none]
        exact hL x (GN_of_param hgA (List.fst_mem_of_mem_zipIdx hxi))
    · simp only [List.length_map, List.length_zipIdx]
      exact Nat.mul_le_mul_right _ (bufParams_length A hgA)
  · simp

variable {A R K D H ctxL}

mutual
theorem len_xf (hR : LenOK R K) (hL : ∀ x ∈ GN A, sizeLen (ctxL x) ≤ H) (hD : descLen A ≤ D) :
    ∀ (ctx : String → Size) (n : Node), (∀ x ∈ Node.names n, sizeLen (ctx x) ≤ H) →
      nodeLen (Node.xf A R ctx ctxL n) ≤ Fx K D H * nodeLen n
  | ctx, .call op ps ins outs, _ => by
    have := len_prefixed (.call op ps ins outs)
    exact le_trans this (Nat.mul_le_mul_right _ (two_le_Fx K D H))
  | ctx, .copy d s c, _ => by
    have := len_prefixed (.copy d s c)
    exact le_trans this (Nat.mul_le_mul_right _ (two_le_Fx K D H))
  | ctx, .select d c x y, _ => by
    have := len_prefixed (.select d c x y)
    exact le_trans this (Nat.mul_le_mul_right _ (two_le_Fx K D H))
  | ctx, .gather d buf x, _ => by
    have := len_prefixed (.gather d buf x)
    exact le_trans this (Nat.mul_le_mul_right _ (two_le_Fx K D H))
  | ctx, .seq ns, h => by
    simp only [Node.names] at h
    simp only [Node.xf, nodeLen]
    exact add_le_mul_add (self_le_mul (by have := two_le_Fx K D H; omega))
      (lenAll_xf hR hL hD ctx ns h)
  | ctx, .parallel i n b, h => by
    have := len_xf hR hL hD ctx b (fun x hx => h x (by simp [Node.names, hx]))
    simp only [Node.xf, nodeLen]
    exact add_le_mul_add (self_le_mul (by have := two_le_Fx K D H; omega)) this
  | ctx, .loop i n b, h => by
    have := len_xf hR hL hD ctx b (fun x hx => h x (by simp [Node.names, hx]))
    simp only [Node.xf, nodeLen]
    exact add_le_mul_add (self_le_mul (by have := two_le_Fx K D H; omega)) this
  | ctx, .until i m s b, h => by
    have := len_xf hR hL hD ctx b (fun x hx => h x (by simp [Node.names, hx]))
    have hs := refLen_prefixed_le (p := ap) (K := Fx K D H)
      (by have := two_le_Fx K D H; simp [ap, a_length]; omega) s
    simp only [Node.xf, nodeLen]
    exact add_le_mul_add (add_le_mul_add (self_le_mul (by have := two_le_Fx K D H; omega))
      hs) this
  | ctx, .oracle o ins outs, h => by
    have hr : ∀ rc ∈ ins ++ outs, sizeLen (ctx rc.1.buf) ≤ H := fun rc hrc =>
      h rc.1.buf (by
        simp only [Node.names, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨rc, hrc, by simp [refNames]⟩)
    have h1 := hR o (ins.map fun (r, c) => (r.prefixed ap, c, ctx r.buf))
      (outs.map fun (r, c) => (r.prefixed ap, c, ctx r.buf))
    have h2 := regs_len H ctx (ins ++ outs) hr
    rw [← List.map_append] at h1
    simp only [Node.xf]
    simp only [nodeLen]
    generalize ((ins ++ outs).map fun rc => refLen rc.1 + sizeLen rc.2).sum = S at *
    generalize (((ins ++ outs).map fun (r, c) => (r.prefixed ap, c, ctx r.buf)).map rl).sum = T
      at *
    refine le_trans h1 ?_
    have e1 : K * (1 + o.length + T) ≤ K * ((H + 2) * (1 + o.length + S)) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have e2 : K * ((H + 2) * (1 + o.length + S)) ≤ Fx K D H * (1 + o.length + S) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by simp only [Fx]; omega)
    omega
  | ctx, .invoke s sz bufs, h => by
    have hw := wbArgs_len A H ctxL ctx s bufs (fun b hb => h b (by simp [Node.names, hb])) hL
    have hg : (((GN A).map ctxL).map sizeLen).sum ≤ descLen A * H := by
      rw [List.map_map]
      refine le_trans (sum_le_len_mul _ H _ fun x hx => hL x hx) ?_
      exact Nat.mul_le_mul_right _ (GN_length A)
    have hb : ((bufs.map (ap ++ ·)).map (1 + ·.length)).sum ≤
        2 * (bufs.map (1 + ·.length)).sum := by
      rw [List.map_map]
      exact sum_map_le_mul 2 _ _ bufs fun b _ => by
        simp [ap, a_length, String.length_append]; omega
    simp only [Node.xf, nodeLen, List.map_append, List.sum_append]
    generalize (bufs.map (1 + ·.length)).sum = Bs at *
    generalize ((bufs.map (ap ++ ·)).map (1 + ·.length)).sum = Bs' at *
    generalize ((wbArgs A ctx ctxL s bufs).map sizeLen).sum = Ws at *
    generalize (((GN A).map ctxL).map sizeLen).sum = Gs at *
    generalize (sz.map sizeLen).sum = Ss at *
    have hF : 2 * D * H + 2 ≤ Fx K D H := by simp only [Fx]; omega
    have k1 : (2 * D * H + 2) * (1 + s.length + Ss + Bs) ≤
        Fx K D H * (1 + s.length + Ss + Bs) := Nat.mul_le_mul_right _ hF
    have k2 : 2 * D * H ≤ 2 * D * H * (1 + s.length + Ss + Bs) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have k3 : (2 * D * H + 2) * (1 + s.length + Ss + Bs) =
        2 * D * H * (1 + s.length + Ss + Bs) + 2 * (1 + s.length + Ss + Bs) := by ring
    have k4 : descLen A * H ≤ D * H := Nat.mul_le_mul_right _ hD
    have k5 : 2 * D * H = D * H + D * H := by ring
    omega
theorem lenAll_xf (hR : LenOK R K) (hL : ∀ x ∈ GN A, sizeLen (ctxL x) ≤ H)
    (hD : descLen A ≤ D) :
    ∀ (ctx : String → Size) (ns : List Node), (∀ x ∈ Node.namesAll ns, sizeLen (ctx x) ≤ H) →
      nodeLenAll (Node.xfAll A R ctx ctxL ns) ≤ Fx K D H * nodeLenAll ns
  | ctx, [], _ => by simp [Node.xfAll, nodeLenAll]
  | ctx, n :: ns, h => by
    simp only [Node.namesAll, List.mem_append] at h
    simp only [Node.xfAll, nodeLenAll]
    exact add_le_mul_add (len_xf hR hL hD ctx n fun x hx => h x (Or.inl hx))
      (lenAll_xf hR hL hD ctx ns fun x hx => h x (Or.inr hx))
end

end Desc

/-! ### Description length of the transformed top level and subgraphs -/

section Graph

variable {A : Implementation}
  {R : String → List (Ref × Size × Size) → List (Ref × Size × Size) → Node} {K : ℕ}

/-- The transformation at the top level grows a description by at most
`Fx K (descLen A) (descLen A + 1)`. -/
theorem len_top_le (hR : LenOK R K) (n : Node) :
    nodeLen (top A R n) ≤ Fx K (descLen A) (descLen A + 1) * nodeLen n :=
  len_xf hR (fun x _ => sizeLen_wexp A x) le_rfl (wexp A) n (fun x _ => sizeLen_wexp A x)

/-- **The transformation at the top level** grows a description by at most
`5 (K + 1) (descLen A + 1)²`. -/
theorem len_top (hR : LenOK R K) (n : Node) :
    nodeLen (top A R n) ≤ 5 * (K + 1) * (descLen A + 1) ^ 2 * nodeLen n := by
  refine le_trans (len_top_le hR n) (Nat.mul_le_mul_right _ ?_)
  simp only [Fx]
  generalize descLen A = D
  exact Nat.le.intro (k := 5 * K * D ^ 2 + 9 * K * D + 2 * K + 3 * D ^ 2 + 8 * D + 3) (by ring)

/-- The description of a subgraph (a summand of `subgraphsLen`). -/
def sgT (g : Subgraph) : ℕ :=
  1 + g.name.length + nodeLen g.body + ((g.sizeParams ++ g.bufParams).map (1 + ·.length)).sum

variable (A) in
theorem sgT_le {g : Subgraph} (hg : g ∈ A.subgraphs) : sgT g ≤ descLen A := by
  rw [descLen_eq]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := sgT) hg)
  have : subgraphsLen A.subgraphs = (A.subgraphs.map sgT).sum := rfl
  omega

variable (A) in
theorem len_wb (x : String) (hx : x.length ≤ descLen A) :
    1 + (wb A x).length ≤ 2 * descLen A + 3 := by
  have := pre_length A
  have : "b".length = 1 := rfl
  simp only [wb, String.length_append]
  omega

variable (A) in
theorem len_wl (x : String) (hx : x.length ≤ descLen A) :
    1 + (wl A x).length ≤ 2 * descLen A + 3 := by
  have := pre_length A
  have : "l".length = 1 := rfl
  simp only [wl, String.length_append]
  omega

theorem len_subgraph (hR : LenOK R K) {D : ℕ} (hD : descLen A ≤ D) {g : Subgraph}
    (hg : g ∈ A.subgraphs) :
    sgT (subgraph A R g) ≤ (Fx K D (2 * D + 3) + 2 + 2 * D * (2 * D + 3)) * sgT g := by
  have hbody : nodeLen g.body ≤ descLen A := le_trans (by simp only [sgT]; omega) (sgT_le A hg)
  have hxf := len_xf (A := A) (D := D) (H := 2 * D + 3) (ctxL := fun x => .var (wl A x)) hR
    (fun x hx => by
      have := len_wl A x (names_length A (GN_names A hx))
      simp only [sizeLen]; omega) hD
    (fun x => .var (if x ∈ g.bufParams then wb A x else wl A x)) g.body
    (fun x hx => by
      have hx' := le_trans (names_len g.body x hx) hbody
      split
      · have := len_wb A x hx'; simp only [sizeLen]; omega
      · have := len_wl A x hx'; simp only [sizeLen]; omega)
  have hb1 : ((g.bufParams.map (wb A)).map (1 + ·.length)).sum ≤ D * (2 * D + 3) := by
    rw [List.map_map]
    refine le_trans (sum_le_len_mul _ (2 * D + 3) _ fun x hx => ?_) ?_
    · have := len_wb A x (le_trans (strs_len (g.sizeParams ++ g.bufParams) x
        (by simp [hx])) (le_trans (by simp only [sgT]; omega) (sgT_le A hg)))
      show 1 + _ ≤ _; omega
    · exact Nat.mul_le_mul_right _ (le_trans (bufParams_length A hg) hD)
  have hb2 : (((GN A).map (wl A)).map (1 + ·.length)).sum ≤ D * (2 * D + 3) := by
    rw [List.map_map]
    refine le_trans (sum_le_len_mul _ (2 * D + 3) _ fun x hx => ?_) ?_
    · have := len_wl A x (names_length A (GN_names A hx))
      show 1 + _ ≤ _; omega
    · exact Nat.mul_le_mul_right _ (le_trans (GN_length A) hD)
  have hb3 : ((g.bufParams.map (ap ++ ·)).map (1 + ·.length)).sum ≤
      2 * (g.bufParams.map (1 + ·.length)).sum := by
    rw [List.map_map]
    exact sum_map_le_mul 2 _ _ _ fun x _ => by simp [ap, a_length]; omega
  have hF := two_le_Fx K D (2 * D + 3)
  simp only [sgT, subgraph, List.map_append, List.sum_append] at hxf hb1 hb2 hb3 ⊢
  generalize Fx K D (2 * D + 3) = F at *
  generalize ((g.bufParams.map (wb A)).map (1 + ·.length)).sum = s1 at *
  generalize (((GN A).map (wl A)).map (1 + ·.length)).sum = s2 at *
  generalize ((g.bufParams.map (ap ++ ·)).map (1 + ·.length)).sum = s3 at *
  generalize (g.bufParams.map (1 + ·.length)).sum = s4 at *
  generalize (g.sizeParams.map (1 + ·.length)).sum = s5 at *
  generalize nodeLen g.body = nb at *
  generalize nodeLen (Node.xf A R _ _ g.body) = nx at *
  rw [show 2 * D * (2 * D + 3) = 2 * (D * (2 * D + 3)) by ring]
  generalize D * (2 * D + 3) = E at *
  have h3 : (2 * E) * 1 ≤ (2 * E) * (1 + g.name.length + nb + (s5 + s4)) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem subgraphsLen_xf (hR : LenOK R K) {D : ℕ} (hD : descLen A ≤ D) :
    subgraphsLen (A.subgraphs.map (subgraph A R)) ≤
      (Fx K D (2 * D + 3) + 2 + 2 * D * (2 * D + 3)) * descLen A := by
  have : subgraphsLen (A.subgraphs.map (subgraph A R)) =
      ((A.subgraphs.map (subgraph A R)).map sgT).sum := rfl
  rw [this, List.map_map]
  refine le_trans (sum_map_le_mul _ _ sgT _ fun g hg => len_subgraph hR hD hg) ?_
  refine Nat.mul_le_mul_left _ ?_
  rw [descLen_eq]
  have : subgraphsLen A.subgraphs = (A.subgraphs.map sgT).sum := rfl
  omega

theorem buffersLen_append (l1 l2 : List Buffer) :
    buffersLen (l1 ++ l2) = buffersLen l1 + buffersLen l2 := by
  simp [buffersLen, List.map_append, List.sum_append]

/-- **The description length of a host graph**: the named sizes of `A`, its own buffers `own`
followed by `A`'s buffers prefixed by `ap`, the transformed subgraphs of `A`, and any algorithms.
-/
theorem descLen_host (hR : LenOK R K) (H : Implementation) (own : List Buffer)
    (hs : H.sizes = A.sizes) (hb : H.buffers = own ++ A.buffers.map (Buffer.prefixed ap))
    (hg : H.subgraphs = A.subgraphs.map (subgraph A R)) :
    descLen H ≤ buffersLen own + algorithmsLen H.algorithms +
      20 * (K + 1) * (descLen A + 1) ^ 3 := by
  have h2 := buffersLen_prefixed_le ap A.buffers
  have h3 := subgraphsLen_xf hR (A := A) (D := descLen A) le_rfl
  have h5 : sizesLen A.sizes + buffersLen A.buffers ≤ descLen A := by rw [descLen_eq A]; omega
  rw [descLen_eq, hs, hb, hg, buffersLen_append]
  rw [show 1 + ap.length = 2 from rfl] at h2
  suffices hG : (Fx K (descLen A) (2 * descLen A + 3) + 2 +
      2 * descLen A * (2 * descLen A + 3)) * descLen A + 2 * descLen A ≤
      20 * (K + 1) * (descLen A + 1) ^ 3 by omega
  simp only [Fx]
  clear h2 h3 h5 hb hg hs
  generalize descLen A = D
  exact Nat.le.intro (k := 20 * K * D ^ 3 + 58 * K * D ^ 2 + 55 * K * D + 20 * K + 12 * D ^ 3 +
    48 * D ^ 2 + 54 * D + 20) (by ring)

end Graph

end SigabaNeo.Graph.OracleXf.Cost
