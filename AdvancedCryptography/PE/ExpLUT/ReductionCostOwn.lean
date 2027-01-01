import PE.ExpLUT.ReductionCostSite

/-!
# The cost of all four own algorithms

The induction estimates description length, round glue and work together. The round glue is
bounded at every environment, including before a nested loop binds its variable. Work needs
the variable classes only for the loops that have already been entered.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Cost

open SigabaNeo.Circuit.Polynomial

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost
open SigabaNeo.Program

namespace Site

structure Costed (cls : Classes) (n : Site → Node) : Prop where
  len : Est axes 1 fun w ↦ nodeLen (n w)
  moves : Est axes 2 fun w ↦ ((n w).refs.map w.move).sum
  work : Est (valid cls) 8 fun w ↦ w.wk (n w)

theorem call {cls : Classes} {op : Op} {ps : List Size} {ins outs : List Ref}
    (hc : callOK cls op ps = true) (hr : (ins ++ outs).all refOK = true) :
    Costed cls fun w ↦ w.code (.call op ps ins outs) := by
  have hp := Est.sum (a := axes) (k := 1) ps (fun s (w : Site) ↦ sizeLen (w.sz s))
    (fun s _ ↦ size_len s)
  have hl := Est.sum (a := axes) (k := 1) (ins ++ outs) (fun r (w : Site) ↦ refLen (w.rf r))
    (fun r h ↦ ref_len r (List.all_eq_true.mp hr r h))
  have hm := Est.sum (a := axes) (k := 2) (ins ++ outs) (fun r (w : Site) ↦ w.move (w.rf r))
    (fun r h ↦ move_est r (List.all_eq_true.mp hr r h))
  have he (w : Site) : w.code (.call op ps ins outs) =
      .call op (ps.map w.sz) (ins.map w.rf) (outs.map w.rf) := by
    simp only [code, Node.map, Node.pfx, List.map_map]
    rfl
  constructor
  · refine (((Est.const (1 + op.impl.size)).add hp).add hl).le fun v _ ↦ ?_
    rw [he, nodeLen, ← List.map_append, List.map_map, List.map_map]
    exact le_rfl
  · refine hm.le fun v _ ↦ ?_
    rw [he, Node.refs, ← List.map_append, List.map_map]
    exact le_rfl
  · simp only [he]
    exact call_est hc _ _

theorem copy {cls : Classes} {d s : Ref} {c : Size}
    (hc : atMost cls 0 c = true) (hd : refOK d = true) (hs : refOK s = true) :
    Costed cls fun w ↦ w.code (.copy d s c) := by
  constructor
  · exact (((Est.const 1).add (ref_len d hd)).add (ref_len s hs)).add (size_len c)
  · exact (move_est d hd).add ((move_est s hs).add (.const 0))
  · have hb := (atMost_eval hc).mul (Est.y (a := valid cls))
    refine ((Est.const 1).add (hb.mono (l := 8) (by decide))).le fun w _ ↦ ?_
    change 1 + (Size.times ((raw w.H).resolve (w.sz c))
      ((raw w.H).widthOf (w.rf d).buf)).eval w.k w.env ≤ _
    rw [Program.raw_resolve, eval_times, value]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (w.width_le d))

theorem select {cls : Classes} {d c a b : Ref} (hr : [d, c, a, b].all refOK = true) :
    Costed cls fun w ↦ w.code (.select d c a b) := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at hr
  obtain ⟨hd, hc, ha, hb⟩ := hr
  constructor
  · exact ((((Est.const 1).add (ref_len d hd)).add (ref_len c hc)).add (ref_len a ha)).add
      (ref_len b hb)
  · exact (move_est d hd).add ((move_est c hc).add ((move_est a ha).add
      ((move_est b hb).add (.const 0))))
  · have hy := Est.y (a := valid cls)
    refine ((Est.const 1).add ((hy.add (hy.add (hy.add (hy.add (.const 0))))).mono
      (l := 8) (by decide))).le fun v _ ↦ ?_
    change v.wk (.select (v.rf d) (v.rf c) (v.rf a) (v.rf b)) ≤ _
    simp only [wk, exactWork, leafGlue, eval_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    exact Nat.add_le_add le_rfl (Nat.add_le_add (v.width_le d) (Nat.add_le_add (v.width_le c)
      (Nat.add_le_add (v.width_le a) (Nat.add_le_add (v.width_le b) le_rfl))))

theorem nil {cls : Classes} : Costed cls fun w ↦ w.code (.seq []) :=
  ⟨.const 1, .const 0, .const 0⟩

theorem cons {cls : Classes} {n : Node} {ns : List Node}
    (hn : Costed cls fun w ↦ w.code n) (hs : Costed cls fun w ↦ w.code (.seq ns)) :
    Costed cls fun w ↦ w.code (.seq (n :: ns)) := by
  constructor
  · refine (hn.len.add hs.len).le fun v _ ↦ ?_
    simp only [code, Node.map, Node.mapAll, Node.pfx, Node.pfxAll, nodeLen, nodeLenAll]
    omega
  · refine (hn.moves.add hs.moves).le fun v _ ↦ ?_
    simp only [code, Node.map, Node.mapAll, Node.pfx, Node.pfxAll, Node.refs, Node.refsAll,
      List.map_append, List.sum_append, le_refl]
  · exact hn.work.add hs.work

/-! ### Loop rounds -/

theorem count_le {cls : Classes} {n : Size} {v : Site}
    (hn : (iterClass cls n).isSome = true) (h : (valid cls).ok v) :
    n.eval v.k v.E ≤ v.X ∧
    (iterClass cls n = some .lg → 2 ^ n.eval v.k v.E ≤ v.X) ∧
    iterClass cls n ≠ some .a := by
  match n with
  | .var x =>
    have hm := h x
    have : v.E x < 2 ^ v.E x := Nat.lt_two_pow_self
    cases hx : cls x with
    | none => simp [iterClass, hx] at hn
    | some c =>
      cases c <;> simp [iterClass, hx, Size.eval] at hn hm ⊢ <;> omega
  | .pow2 (.var x) =>
    simp only [iterClass] at hn
    split at hn
    · rename_i he
      simp [iterClass, he, Size.eval, (h x).2.1 he]
    · contradiction
  | .const _ | .kappa | .add _ _ | .mul _ _ | .clog2 _
  | .pow2 (.const _) | .pow2 .kappa | .pow2 (.add _ _) | .pow2 (.mul _ _)
  | .nthRoot _ _ | .pow2 (.nthRoot _ _)
  | .pow2 (.clog2 _) | .pow2 (.pow2 _) => simp [iterClass] at hn

def turn (w : Site) (j : String) (r : ℕ) : Site :=
  { w with env := bindVar w.env (w.q ++ j) r, i := w.q ++ j }

theorem turn_valid {cls : Classes} {n : Size} {j : String} {w : Site} {r : ℕ}
    (hj : j ∉ Body.ownSizeNames) (hn : (iterClass cls n).isSome = true)
    (h : (valid cls).ok w) (hr : r < (w.sz n).eval w.k w.env) :
    (valid (enter cls j n)).ok (w.turn j r) := by
  rw [value] at hr
  have henv : (w.turn j r).E = bindVar w.E j r := by
    funext x
    simp only [E, turn, bindVar_pfx, substEnv, bindVar]
    by_cases he : x = j
    · subst x
      simp [osub, show j ∉ ownRaw.sizes.map Prod.fst from hj]
    · by_cases hm : x ∈ ownRaw.sizes.map Prod.fst <;> simp [osub, hm, he, Size.eval]
  intro x
  rw [henv]
  by_cases hx : x = j
  · subst x
    obtain ⟨h1, h2, h3⟩ := count_le hn h
    simp only [turn, enter, bindVar, ite_true]
    exact ⟨fun _ ↦ hr.le.trans h1,
      fun hg ↦ (Nat.pow_le_pow_right (by decide) hr.le).trans (h2 hg),
      fun ha ↦ False.elim (h3 ha)⟩
  · simp only [turn, enter, bindVar, hx, ite_false]
    exact h x

theorem code_loop (w : Site) {j : String} (n : Size) (b : Node)
    (hj : j ∉ Body.ownSizeNames) :
    w.code (.loop j n b) = .loop (w.q ++ j) (w.sz n) (w.code b) := by
  have he : (fun x ↦ if x = j then none else osub w.C x) = osub w.C := by
    funext x
    by_cases hx : x = j
    · subst x
      simp [osub, show j ∉ ownRaw.sizes.map Prod.fst from hj]
    · simp [hx]
  simp only [code, Node.map, he, Node.pfx]
  rfl

theorem loop {cls : Classes} {j : String} {n : Size} {b : Node}
    (hj : j ∉ Body.ownSizeNames) (hn : (iterClass cls n).isSome = true)
    (hb : Costed (enter cls j n) fun w ↦ w.code b) :
    Costed cls fun w ↦ w.code (.loop j n b) := by
  constructor
  · refine ((((Est.const 1).add (var_len j)).add (size_len n)).add hb.len).le
      fun v _ ↦ ?_
    rw [v.code_loop _ _ hj, nodeLen]
  · refine hb.moves.le fun v _ ↦ ?_
    rw [v.code_loop _ _ hj, Node.refs]
  · obtain ⟨F, hF, hB⟩ := hb.work.witness
    obtain ⟨G, hG, hM⟩ := hb.moves.witness
    have hR := hF.add ((Est.const 1).add (hG.mono (by decide)))
    have hU := (Est.x (a := valid cls)).mul (hR.compose Est.x Est.y)
    refine hU.le fun v hv ↦ ?_
    rw [wk, v.code_loop _ _ hj, exactWork]
    refine (sum_range_le _ (F (v.X, v.Y) + (1 + G (v.X, v.Y))) _ ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · intro r hr
      rw [roundGlue_eval]
      exact Nat.add_le_add (hB (v.turn j r) (turn_valid hj hn hv hr))
        (Nat.add_le_add le_rfl (hM (v.turn j r) trivial))
    · rw [value]
      exact (count_le hn hv).1

mutual
theorem costed : ∀ (n : Node) (cls : Classes), checkNode cls n = true →
    Costed cls fun w ↦ w.code n
  | .call _ _ _ _, _, h => by
    simp only [checkNode, Bool.and_eq_true] at h
    exact call h.1 h.2
  | .seq ns, cls, h => costedList ns cls h
  | .copy _ _ _, _, h => by
    simp only [checkNode, Bool.and_eq_true] at h
    exact copy h.1.1 h.1.2 h.2
  | .select _ _ _ _, _, h => select h
  | .loop j n b, cls, h => by
    simp only [checkNode, Bool.and_eq_true] at h
    exact loop (by simpa using h.1.1) h.1.2 (costed b (enter cls j n) h.2)
  | .parallel .., _, h | .until .., _, h | .invoke .., _, h | .oracle .., _, h
  | .gather .., _, h => by simp [checkNode] at h

theorem costedList : ∀ (ns : List Node) (cls : Classes), checkList cls ns = true →
    Costed cls fun w ↦ w.code (.seq ns)
  | [], _, _ => nil
  | n :: ns, cls, h => by
    simp only [checkList, Bool.and_eq_true] at h
    exact cons (costed n cls h.1) (costedList ns cls h.2)
end

def total (w : Site) (alg : String) : ℕ :=
  nodeLen ((ownNode w.C alg).pfx w.q) + w.wk ((ownNode w.C alg).pfx w.q)

theorem total_est (alg : String) (ha : alg ∈ ["init", "sel", "key", "chal"]) :
    Est axes 8 (fun w ↦ w.total alg) := by
  have h := List.all_eq_true.mp algorithms_checked alg ha
  unfold checkAlg at h
  unfold total ownNode
  cases eq : ownRaw.algorithm? alg with
  | none => simp [eq] at h
  | some a =>
    rw [eq] at h
    have hb := costed (ownRaw.body a) global h
    exact (hb.len.mono (by decide)).add (hb.work.weaken rfl rfl (fun v _ ↦ v.global_valid))

/-- A common bound for any of the four algorithms in any admissible host, including their
descriptions after prefixing. -/
theorem own_bound :
    ∃ F, Poly 8 F ∧ ∀ (w : Site) (alg : String), alg ∈ ["init", "sel", "key", "chal"] →
      w.total alg ≤ F (w.X, w.Y) := by
  have hs := Est.sum (a := axes) (k := 8) ["init", "sel", "key", "chal"]
    (fun alg w ↦ total w alg) total_est
  obtain ⟨F, hF, h⟩ := hs.witness
  exact ⟨F, hF, fun w alg ha ↦
    (List.le_sum_of_mem (List.mem_map_of_mem (f := w.total) ha)).trans (h w trivial)⟩

end Site

end AdvancedCryptography.ExpLUT.Red.Cost
