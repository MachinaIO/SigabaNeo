import SigabaNeoStd.Examples.Regev.ReductionCostBoundBase

/-!
# The cost of the reduction: names of the adversary

Every name of the adversary's graph `A` is at most `descLen A` long, and there are at most
`descLen A` of them in its subgraphs (`Red.GN_length`): each occurrence of a name is written in the
description. Hence the prefix `pre A` is at most `descLen A + 1` long (`Red.pre_length`).
-/

namespace SigabaNeo.Examples.Regev.Red

open SigabaNeo.Graph SigabaNeo.Program

theorem vars_len : ∀ (e : Size), ∀ x ∈ e.vars, x.length < sizeLen e
  | .const _, x, h | .kappa, x, h => by simp [Size.vars] at h
  | .var y, x, h => by simp only [Size.vars, List.mem_singleton] at h; subst h; simp [sizeLen]
  | .add a b, x, h | .mul a b, x, h => by
    simp only [Size.vars, List.mem_append] at h
    rcases h with h | h
    · have := vars_len a x h; simp [sizeLen]; omega
    · have := vars_len b x h; simp [sizeLen]; omega
  | .clog2 a, x, h | .pow2 a, x, h => by
    simp only [Size.vars] at h
    have := vars_len a x h; simp [sizeLen]; omega

theorem vars_count : ∀ (e : Size), e.vars.length ≤ sizeLen e
  | .const _ | .kappa => by simp [Size.vars]
  | .var y => by simp [Size.vars, sizeLen]
  | .add a b | .mul a b => by
    have := vars_count a; have := vars_count b
    simp only [Size.vars, List.length_append, sizeLen]; omega
  | .clog2 a | .pow2 a => by
    have := vars_count a; simp only [Size.vars, sizeLen]; omega

theorem terms_len (ts : List (String × Size)) (x : String)
    (h : x ∈ ts.flatMap fun t => t.1 :: t.2.vars) :
    x.length ≤ (ts.map fun t => 1 + t.1.length + sizeLen t.2).sum := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    obtain ⟨v, c⟩ := t
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons] at h ih
    simp only [List.map_cons, List.sum_cons]
    rcases h with (rfl | h) | h
    · omega
    · have := vars_len c x h; omega
    · have := ih h; omega

theorem terms_count (ts : List (String × Size)) :
    (ts.flatMap fun t => t.1 :: t.2.vars).length ≤
      (ts.map fun t => 1 + t.1.length + sizeLen t.2).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨v, c⟩ := t
    have := vars_count c
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem refNames_len (r : Ref) (x : String) (h : x ∈ refNames r) : x.length ≤ refLen r := by
  simp only [refNames, List.mem_cons, List.mem_append] at h
  simp only [refLen, indexLen]
  rcases h with (rfl | h) | h
  · omega
  · have := vars_len _ x h; omega
  · have := terms_len _ x h; omega

theorem refNames_count (r : Ref) : (refNames r).length ≤ refLen r := by
  have := vars_count r.idx.base
  have := terms_count r.idx.terms
  simp only [refNames, List.length_cons, List.length_append, refLen, indexLen]
  omega

theorem flatMap_len {α : Type} (l : List α) (f : α → List String) (g : α → ℕ)
    (hf : ∀ a ∈ l, ∀ x ∈ f a, x.length ≤ g a) (x : String) (h : x ∈ l.flatMap f) :
    x.length ≤ (l.map g).sum := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp h
  exact le_trans (hf a ha x hx) (List.le_sum_of_mem (List.mem_map_of_mem ha))

theorem flatMap_count {α : Type} (l : List α) (f : α → List String) (g : α → ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ g a) : (l.flatMap f).length ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := hf a (by simp)
    have := ih fun b hb => hf b (by simp [hb])
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

mutual
theorem names_len : ∀ (n : Node), ∀ x ∈ Node.names n, x.length ≤ nodeLen n
  | .call op ps ins outs, x, h => by
    simp only [Node.names, List.mem_append] at h
    simp only [nodeLen]
    rcases h with h | h
    · have := flatMap_len ps Size.vars sizeLen (fun e _ y hy => (vars_len e y hy).le) x h
      omega
    · have := flatMap_len (ins ++ outs) refNames refLen (fun r _ y hy => refNames_len r y hy) x h
      omega
  | .seq ns, x, h => by
    simp only [Node.names] at h; simp only [nodeLen]
    have := namesAll_len ns x h; omega
  | .parallel i n b, x, h | .loop i n b, x, h => by
    simp only [Node.names, List.mem_cons, List.mem_append] at h
    simp only [nodeLen]
    rcases h with (rfl | h) | h
    · omega
    · have := vars_len n x h; omega
    · have := names_len b x h; omega
  | .until i m s b, x, h => by
    simp only [Node.names, List.mem_cons, List.mem_append] at h
    simp only [nodeLen]
    rcases h with ((rfl | h) | h) | h
    · omega
    · have := vars_len m x h; omega
    · have := refNames_len s x h; omega
    · have := names_len b x h; omega
  | .copy d s c, x, h => by
    simp only [Node.names, List.mem_append] at h
    simp only [nodeLen]
    rcases h with (h | h) | h
    · have := refNames_len d x h; omega
    · have := refNames_len s x h; omega
    · have := vars_len c x h; omega
  | .select d c p q, x, h => by
    simp only [Node.names, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at h
    simp only [nodeLen]
    rcases h with h | h | h | h
    · have := refNames_len d x h; omega
    · have := refNames_len c x h; omega
    · have := refNames_len p x h; omega
    · have := refNames_len q x h; omega
  | .gather d buf p, x, h => by
    simp only [Node.names, List.mem_cons, List.mem_append] at h
    simp only [nodeLen]
    rcases h with (rfl | h) | h
    · omega
    · have := refNames_len d x h; omega
    · have := refNames_len p x h; omega
  | .oracle o ins outs, x, h => by
    simp only [Node.names, List.mem_cons] at h
    simp only [nodeLen]
    rcases h with rfl | h
    · omega
    · have := flatMap_len (ins ++ outs) (fun rc => refNames rc.1 ++ rc.2.vars)
        (fun rc => refLen rc.1 + sizeLen rc.2) (fun rc _ y hy => by
          simp only [List.mem_append] at hy
          rcases hy with hy | hy
          · have := refNames_len rc.1 y hy; omega
          · have := vars_len rc.2 y hy; omega) x h
      omega
  | .invoke s sz bufs, x, h => by
    simp only [Node.names, List.mem_cons, List.mem_append] at h
    simp only [nodeLen]
    rcases h with (rfl | h) | h
    · omega
    · have := flatMap_len sz Size.vars sizeLen (fun e _ y hy => (vars_len e y hy).le) x h
      omega
    · have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun b : String => 1 + b.length) h)
      omega
theorem namesAll_len : ∀ (ns : List Node), ∀ x ∈ Node.namesAll ns, x.length ≤ nodeLenAll ns
  | [], x, h => by simp [Node.namesAll] at h
  | n :: ns, x, h => by
    simp only [Node.namesAll, List.mem_append] at h
    simp only [nodeLenAll]
    rcases h with h | h
    · have := names_len n x h; omega
    · have := namesAll_len ns x h; omega
end

theorem strs_len (l : List String) (x : String) (h : x ∈ l) :
    x.length ≤ (l.map (1 + ·.length)).sum := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun b : String => 1 + b.length) h)
  omega

theorem strs_count (l : List String) : l.length ≤ (l.map (1 + ·.length)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

mutual
theorem names_count : ∀ (n : Node), (Node.names n).length ≤ nodeLen n
  | .call op ps ins outs => by
    have := flatMap_count ps Size.vars sizeLen (fun e _ => vars_count e)
    have := flatMap_count (ins ++ outs) refNames refLen (fun r _ => refNames_count r)
    simp only [Node.names, List.length_append, nodeLen]; omega
  | .seq ns => by
    have := namesAll_count ns; simp only [Node.names, nodeLen]; omega
  | .parallel i n b | .loop i n b => by
    have := vars_count n; have := names_count b
    simp only [Node.names, List.length_cons, List.length_append, nodeLen]; omega
  | .until i m s b => by
    have := vars_count m; have := names_count b; have := refNames_count s
    simp only [Node.names, List.length_cons, List.length_append, nodeLen]; omega
  | .copy d s c => by
    have := vars_count c; have := refNames_count d; have := refNames_count s
    simp only [Node.names, List.length_append, nodeLen]; omega
  | .select d c p q => by
    have := refNames_count d; have := refNames_count c
    have := refNames_count p; have := refNames_count q
    simp only [Node.names, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, nodeLen]; omega
  | .gather d buf p => by
    have := refNames_count d; have := refNames_count p
    simp only [Node.names, List.length_cons, List.length_append, nodeLen]; omega
  | .oracle o ins outs => by
    have := flatMap_count (ins ++ outs) (fun rc => refNames rc.1 ++ rc.2.vars)
      (fun rc => refLen rc.1 + sizeLen rc.2) (fun rc _ => by
        have := refNames_count rc.1; have := vars_count rc.2
        simp only [List.length_append]; omega)
    simp only [Node.names, List.length_cons, nodeLen]; omega
  | .invoke s sz bufs => by
    have := flatMap_count sz Size.vars sizeLen (fun e _ => vars_count e)
    have := strs_count bufs
    simp only [Node.names, List.length_cons, List.length_append, nodeLen]; omega
theorem namesAll_count : ∀ (ns : List Node), (Node.namesAll ns).length ≤ nodeLenAll ns
  | [] => by simp [Node.namesAll, nodeLenAll]
  | n :: ns => by
    have := names_count n; have := namesAll_count ns
    simp only [Node.namesAll, List.length_append, nodeLenAll]; omega
end

section Graph

variable (A : Implementation)

theorem names_length {x : String} (h : x ∈ names A) : x.length ≤ descLen A := by
  rw [descLen_eq]
  simp only [names, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · refine le_trans (flatMap_len _ _ (fun (y, e) => 1 + y.length + sizeLen e) ?_ x h) ?_
    · intro ye _ z hz
      obtain ⟨y, e⟩ := ye
      simp only [List.mem_cons] at hz ⊢
      rcases hz with rfl | hz
      · omega
      · have := vars_len e z hz; omega
    · simp only [sizesLen]; omega
  · refine le_trans (flatMap_len _ _ (fun b => 1 + b.name.length + sizeLen b.length +
      sizeLen b.width) ?_ x h) ?_
    · intro b _ z hz
      simp only [List.mem_cons, List.mem_append] at hz
      rcases hz with (rfl | hz) | hz
      · omega
      · have := vars_len _ z hz; omega
      · have := vars_len _ z hz; omega
    · simp only [buffersLen]; omega
  · refine le_trans (flatMap_len _ _ (fun g => 1 + g.name.length + nodeLen g.body +
      ((g.sizeParams ++ g.bufParams).map (1 + ·.length)).sum) ?_ x h) ?_
    · intro g _ z hz
      simp only [List.mem_cons, List.mem_append] at hz
      rcases hz with ((rfl | hz) | hz) | hz
      · omega
      · have := strs_len (g.sizeParams ++ g.bufParams) z (by simp [hz]); omega
      · have := strs_len (g.sizeParams ++ g.bufParams) z (by simp [hz]); omega
      · have := names_len _ z hz; omega
    · simp only [subgraphsLen]; omega
  · refine le_trans (flatMap_len _ _ (fun a => 1 + a.name.length + nodeLen a.body +
      ((a.inputs ++ a.outputs).map (1 + ·.length)).sum) ?_ x h) ?_
    · intro a _ z hz
      simp only [List.mem_cons, List.mem_append] at hz
      rcases hz with ((rfl | hz) | hz) | hz
      · omega
      · have := strs_len (a.inputs ++ a.outputs) z (by simp [hz]); omega
      · have := strs_len (a.inputs ++ a.outputs) z (by simp [hz]); omega
      · have := names_len _ z hz; omega
    · simp only [algorithmsLen]; omega

theorem foldl_max_le (l : List String) (D : ℕ) (h : ∀ x ∈ l, x.length ≤ D) :
    ∀ k ≤ D, l.foldl (fun k x => max k x.length) k ≤ D := by
  induction l with
  | nil => intro k hk; simpa using hk
  | cons y l ih =>
    intro k hk
    exact ih (fun x hx => h x (by simp [hx])) _ (max_le hk (h y (by simp)))

theorem pre_length : (pre A).length ≤ descLen A + 1 := by
  have := foldl_max_le (names A) (descLen A) (fun x hx => names_length A hx) 0 (Nat.zero_le _)
  simp only [pre, String.length_ofList, List.length_replicate]
  omega

theorem GN_names {x : String} (h : x ∈ GN A) : x ∈ names A := by
  simp only [GN, List.mem_flatMap, List.mem_append] at h
  obtain ⟨g, hg, h | h⟩ := h
  · simp only [names, List.mem_append, List.mem_flatMap, List.mem_cons]
    exact Or.inl (Or.inr ⟨g, hg, by simp [h]⟩)
  · exact names_of_body hg h

theorem GN_length : (GN A).length ≤ descLen A := by
  rw [descLen_eq]
  have : (GN A).length ≤ subgraphsLen A.subgraphs := by
    unfold GN subgraphsLen
    refine flatMap_count _ _ _ fun g _ => ?_
    have := names_count g.body
    have := strs_count (g.sizeParams ++ g.bufParams)
    simp only [List.length_append, List.map_append, List.sum_append] at this ⊢
    omega
  omega

theorem bufParams_length {g : Subgraph} (hg : g ∈ A.subgraphs) :
    g.bufParams.length ≤ descLen A := by
  rw [descLen_eq]
  have h1 : g.bufParams.length ≤ 1 + g.name.length + nodeLen g.body +
      ((g.sizeParams ++ g.bufParams).map (1 + ·.length)).sum := by
    have := strs_count (g.sizeParams ++ g.bufParams)
    simp only [List.length_append] at this
    omega
  have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun g : Subgraph =>
    1 + g.name.length + nodeLen g.body + ((g.sizeParams ++ g.bufParams).map (1 + ·.length)).sum) hg)
  simp only [subgraphsLen]
  omega

theorem buffer_sizeLen {x : String} {b : Buffer} (h : A.buffer? x = some b) :
    1 + b.name.length + sizeLen b.length + sizeLen b.width ≤ descLen A := by
  rw [descLen_eq]
  have hb := List.mem_of_find?_eq_some h
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun b : Buffer =>
    1 + b.name.length + sizeLen b.length + sizeLen b.width) hb)
  simp only [buffersLen]
  omega

theorem sizeLen_wexp (x : String) : sizeLen (wexp A x) ≤ descLen A + 1 := by
  unfold wexp
  cases h : A.buffer? x with
  | none => simp [sizeLen, Nat.size]
  | some b => have := buffer_sizeLen A h; simp; omega

theorem sizeLen_lexp (x : String) : sizeLen (lexp A x) ≤ descLen A + 1 := by
  unfold lexp
  cases h : A.buffer? x with
  | none => simp [sizeLen, Nat.size]
  | some b => have := buffer_sizeLen A h; simp; omega

end Graph

end SigabaNeo.Examples.Regev.Red
