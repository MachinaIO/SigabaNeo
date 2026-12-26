import SigabaNeoStd.Examples.Regev.ReductionGraph
import SigabaNeoStd.Machines.Graph.RenameRun

/-!
# Expanding the reduction's graph

The body of the reduction's algorithm, with the transformed subgraphs expanded, is `setup`
followed by the transformation of the expanded body of the adversary's algorithm
(`Red.body_rgraph`): expanding commutes with `Node.xf`.

* `xf_map`: substituting the arguments of a transformed subgraph into its transformed body is
  transforming the instantiated body. The width parameters `wb`, `wl` and the buffer prefix `ap`
  never meet a name of `A`, which is shorter than `pre A`.
* `inline_top`, `expand_top`: inlining, and so expanding, commutes with `top`.
-/

namespace SigabaNeo.Examples.Regev.Red

open SigabaNeo.Graph

/-! ### Substitution congruence -/

theorem size_subst_congr {σ σ' : String → Option Size} :
    ∀ e : Size, (∀ x ∈ e.vars, σ x = σ' x) → e.subst σ = e.subst σ'
  | .const _, _ | .kappa, _ => rfl
  | .var x, h => by simp [Size.subst, h x (by simp [Size.vars])]
  | .add a b, h => by
    simp only [Size.vars, List.mem_append] at h
    simp only [Size.subst, size_subst_congr a fun x hx => h x (Or.inl hx),
      size_subst_congr b fun x hx => h x (Or.inr hx)]
  | .mul a b, h => by
    simp only [Size.vars, List.mem_append] at h
    simp only [Size.subst, size_subst_congr a fun x hx => h x (Or.inl hx),
      size_subst_congr b fun x hx => h x (Or.inr hx)]
  | .clog2 a, h => by
    simp only [Size.vars] at h
    simp only [Size.subst, size_subst_congr a h]
  | .pow2 a, h => by
    simp only [Size.vars] at h
    simp only [Size.subst, size_subst_congr a h]

theorem foldl_congr_mem {α β : Type} (f g : β → α → β) :
    ∀ l : List α, (∀ b, ∀ a ∈ l, f b a = g b a) → ∀ b, l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, h, b => by
    simp only [List.foldl_cons, h b a List.mem_cons_self]
    exact foldl_congr_mem f g l (fun b a ha => h b a (List.mem_cons_of_mem _ ha)) _

theorem index_subst_congr {σ σ' : String → Option Size} (x : Index)
    (h : ∀ v ∈ x.base.vars ++ x.terms.flatMap (fun (v, c) => v :: c.vars), σ v = σ' v) :
    x.subst σ = x.subst σ' := by
  obtain ⟨base, terms⟩ := x
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons] at h
  have ht : ∀ p ∈ terms, σ p.1 = σ' p.1 ∧ p.2.subst σ = p.2.subst σ' := by
    rintro ⟨v, c⟩ hp
    exact ⟨h v (Or.inr ⟨(v, c), hp, Or.inl rfl⟩),
      size_subst_congr c fun y hy => h y (Or.inr ⟨(v, c), hp, Or.inr hy⟩)⟩
  have hb := size_subst_congr base fun y hy => h y (Or.inl hy)
  simp only [Index.subst, List.partition_eq_filter_filter]
  have h1 : terms.filter (fun p => (σ p.1).isSome) = terms.filter (fun p => (σ' p.1).isSome) :=
    List.filter_congr fun p hp => by rw [(ht p hp).1]
  have h2 : terms.filter (not ∘ fun p => (σ p.1).isSome) =
      terms.filter (not ∘ fun p => (σ' p.1).isSome) :=
    List.filter_congr fun p hp => by simp only [Function.comp_apply, (ht p hp).1]
  rw [h1, h2, hb]
  congr 1
  · refine foldl_congr_mem _ _ _ (fun b p hp => ?_) _
    have hp' := (List.mem_filter.mp hp).1
    rw [(ht p hp').1, (ht p hp').2]
  · refine List.map_congr_left fun p hp => ?_
    rw [(ht p (List.mem_filter.mp hp).1).2]

/-! ### List helpers -/

theorem mapAll_eq_map (σ : String → Option Size) (ρ : String → String) (ns : List Node) :
    Node.mapAll σ ρ ns = ns.map (Node.map σ ρ) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [Node.mapAll, ih]

theorem inlineAll_eq_map' (subs : List Subgraph) (ns : List Node) :
    Node.inlineAll subs ns = ns.map (Node.inline subs) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [Node.inlineAll, ih]

theorem hasInvokeAll_eq (ns : List Node) : Node.hasInvokeAll ns = ns.any Node.hasInvoke := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [Node.hasInvokeAll, ih]

mutual
theorem inline_of_hasInvoke' (subs : List Subgraph) :
    ∀ n : Node, n.hasInvoke = false → n.inline subs = n
  | .seq ns, h => by
    simp only [Node.hasInvoke] at h
    simp only [Node.inline, inlineAll_of_hasInvoke' subs ns h]
  | .parallel i n b, h => by
    simp only [Node.hasInvoke] at h; simp only [Node.inline, inline_of_hasInvoke' subs b h]
  | .loop i n b, h => by
    simp only [Node.hasInvoke] at h; simp only [Node.inline, inline_of_hasInvoke' subs b h]
  | .until i m s b, h => by
    simp only [Node.hasInvoke] at h; simp only [Node.inline, inline_of_hasInvoke' subs b h]
  | .invoke .., h => by simp [Node.hasInvoke] at h
  | .call .., _ | .copy .., _ | .select .., _ | .gather .., _ | .oracle .., _ => by
    simp [Node.inline]

theorem inlineAll_of_hasInvoke' (subs : List Subgraph) :
    ∀ ns : List Node, Node.hasInvokeAll ns = false → Node.inlineAll subs ns = ns
  | [], _ => rfl
  | n :: ns, h => by
    simp only [Node.hasInvokeAll, Bool.or_eq_false_iff] at h
    simp only [Node.inlineAll, inline_of_hasInvoke' subs n h.1,
      inlineAll_of_hasInvoke' subs ns h.2]
end

theorem lookup_zip_none {β : Type} (x : String) :
    ∀ (l : List String) (m : List β), (∀ k ∈ l, x ≠ k) → (l.zip m).lookup x = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k :: l, b :: m, h => by
    have hx : (x == k) = false := by simpa using h k List.mem_cons_self
    simp only [List.zip_cons_cons, List.lookup_cons, hx]
    exact lookup_zip_none x l m fun k' hk' => h k' (List.mem_cons_of_mem _ hk')

theorem lookup_zip_map_inj {β : Type} (f : String → String) (hf : ∀ a b, f a = f b → a = b)
    (g : String → β) (x : String) :
    ∀ l : List String, x ∈ l → ((l.map f).zip (l.map g)).lookup (f x) = some (g x)
  | [], h => by simp at h
  | k :: l, h => by
    by_cases hk : x = k
    · subst hk; simp
    · have hx : (f x == f k) = false := by simpa using fun e => hk (hf _ _ e)
      simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, hx]
      exact lookup_zip_map_inj f hf g x l (by simpa [hk] using h)

/-! ### Short names -/

/-- A name shorter than the prefix `pre A`: every name of `A` is short. -/
def Short (A : Implementation) (x : String) : Prop := x.length < (pre A).length

theorem foldl_max_ge (l : List String) :
    ∀ k : ℕ, k ≤ l.foldl (fun k x => max k x.length) k ∧
      ∀ x ∈ l, x.length ≤ l.foldl (fun k x => max k x.length) k := by
  induction l with
  | nil => intro k; simp
  | cons y l ih =>
    intro k
    obtain ⟨h1, h2⟩ := ih (max k y.length)
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

theorem short_of_names {A : Implementation} {x : String} (h : x ∈ names A) : Short A x := by
  have := (foldl_max_ge (names A) 0).2 x h
  simp only [Short, pre, String.length_ofList, List.length_replicate]
  omega

theorem wb_long (A : Implementation) (x : String) : ¬ Short A (wb A x) := by
  simp [Short, wb]; omega

theorem wl_long (A : Implementation) (x : String) : ¬ Short A (wl A x) := by
  simp [Short, wl]; omega

theorem jv_long (A : Implementation) : ¬ Short A (jv A) := by
  simp [Short, jv]

theorem wb_inj (A : Implementation) (x y : String) (h : wb A x = wb A y) : x = y := by
  simpa [wb, String.append_assoc] using h

theorem wl_inj (A : Implementation) (x y : String) (h : wl A x = wl A y) : x = y := by
  simpa [wl, String.append_assoc] using h

theorem wb_ne_wl (A : Implementation) (x y : String) : wb A x ≠ wl A y := by
  intro h
  simp only [wb, wl, String.append_assoc, String.append_right_inj] at h
  have := congrArg String.toList h
  simp at this

theorem ne_of_short {A : Implementation} {x y : String} (hx : Short A x) (hy : ¬ Short A y) :
    y ≠ x := fun e => hy (e ▸ hx)

theorem names_of_body {A : Implementation} {g : Subgraph} (hg : g ∈ A.subgraphs) {x : String}
    (hx : x ∈ Node.names g.body) : x ∈ names A := by
  simp only [names, List.mem_append, List.mem_flatMap, List.mem_cons]
  exact Or.inl (Or.inr ⟨g, hg, by simp [hx]⟩)

theorem GN_of_body {A : Implementation} {g : Subgraph} (hg : g ∈ A.subgraphs) {x : String}
    (hx : x ∈ Node.names g.body) : x ∈ GN A := by
  simp only [GN, List.mem_flatMap, List.mem_append]
  exact ⟨g, hg, Or.inr hx⟩

theorem GN_of_param {A : Implementation} {g : Subgraph} (hg : g ∈ A.subgraphs) {x : String}
    (hx : x ∈ g.bufParams) : x ∈ GN A := by
  simp only [GN, List.mem_flatMap, List.mem_append]
  exact ⟨g, hg, Or.inl hx⟩

/-! ### The transformation commutes with substitution -/

/-- A region with its count and width substituted and its buffer renamed. -/
def trip (τ : String → Option Size) (ρ : String → String) (t : Ref × Size × Size) :
    Ref × Size × Size :=
  ((t.1.subst τ).rename ρ, t.2.1.subst τ, t.2.2.subst τ)

/-- The replacement `R` commutes with substitution and with renamings that fix the names fresh
for `ap`. -/
def RCommutes (R : String → List (Ref × Size × Size) → List (Ref × Size × Size) → Node) :
    Prop :=
  ∀ o ins outs τ ρ, (∀ x, Fresh ap x → ρ x = x) →
    (R o ins outs).map τ ρ = R o (ins.map (trip τ ρ)) (outs.map (trip τ ρ))

theorem ref_xmap {τ τ' : String → Option Size} {ρ ρ' : String → String}
    (hρ : ∀ b, ρ' (ap ++ b) = ap ++ ρ b) (r : Ref) (h : ∀ x ∈ refNames r, τ' x = τ x) :
    ((r.prefixed ap).subst τ').rename ρ' = ((r.subst τ).rename ρ).prefixed ap := by
  obtain ⟨buf, idx⟩ := r
  simp only [Ref.prefixed, Ref.subst, Ref.rename, hρ, Ref.mk.injEq, true_and]
  exact index_subst_congr idx fun v hv => h v (by simp only [refNames]; simp_all)

section Xf

variable (A : Implementation)
  (R : String → List (Ref × Size × Size) → List (Ref × Size × Size) → Node)

mutual
theorem xf_map (hR : RCommutes R) (c : String → String) (hc : ∀ x, ¬ Short A (c x))
    (ρ ρ' : String → String) (hρ : ∀ b, ρ' (ap ++ b) = ap ++ ρ b)
    (hρF : ∀ x, Fresh ap x → ρ' x = x) :
    ∀ (τ τ' : String → Option Size) (n : Node), (∀ x ∈ Node.names n, Short A x) →
      (∀ x ∈ Node.names n, τ' x = τ x) →
      (∀ x ∈ Node.names n, τ' (c x) = some (wexp A (ρ x))) →
      (∀ x ∈ GN A, τ' (wl A x) = some (wexp A x)) →
      (Node.xf A R (fun x => .var (c x)) (fun x => .var (wl A x)) n).map τ' ρ' =
        Node.xf A R (wexp A) (wexp A) (n.map τ ρ)
  | τ, τ', .call op ps ins outs, hN, hτ, hC, hL => by
    simp only [Node.xf, Node.map, List.map_map, Node.call.injEq, true_and]
    refine ⟨List.map_congr_left fun p hp => size_subst_congr p fun x hx => hτ x ?_,
      List.map_congr_left fun r hr => ref_xmap hρ r fun x hx => hτ x ?_,
      List.map_congr_left fun r hr => ref_xmap hρ r fun x hx => hτ x ?_⟩
    all_goals simp only [Node.names, List.mem_append, List.mem_flatMap]
    · exact Or.inl ⟨p, hp, hx⟩
    · exact Or.inr ⟨r, Or.inl hr, hx⟩
    · exact Or.inr ⟨r, Or.inr hr, hx⟩
  | τ, τ', .seq ns, hN, hτ, hC, hL => by
    simp only [Node.names] at hN hτ hC
    simp only [Node.xf, Node.map,
      xfAll_map hR c hc ρ ρ' hρ hρF τ τ' ns hN hτ hC hL]
  | τ, τ', .parallel i n b, hN, hτ, hC, hL => by
    have hi : Short A i := hN i (by simp [Node.names])
    have hb : ∀ x ∈ Node.names b, x ∈ Node.names (.parallel i n b) := fun x hx => by
      simp [Node.names, hx]
    simp only [Node.xf, Node.map, Node.parallel.injEq, true_and]
    refine ⟨size_subst_congr n fun x hx => hτ x (by simp [Node.names, hx]), ?_⟩
    refine xf_map hR c hc ρ ρ' hρ hρF _ _ b (fun x hx => hN x (hb x hx)) (fun x hx => ?_)
      (fun x hx => ?_) (fun x hx => ?_)
    · by_cases h : x = i
      · simp [h]
      · simp [h, hτ x (hb x hx)]
    · simp [ne_of_short hi (hc x), hC x (hb x hx)]
    · simp [ne_of_short hi (wl_long A x), hL x hx]
  | τ, τ', .loop i n b, hN, hτ, hC, hL => by
    have hi : Short A i := hN i (by simp [Node.names])
    have hb : ∀ x ∈ Node.names b, x ∈ Node.names (.loop i n b) := fun x hx => by
      simp [Node.names, hx]
    simp only [Node.xf, Node.map, Node.loop.injEq, true_and]
    refine ⟨size_subst_congr n fun x hx => hτ x (by simp [Node.names, hx]), ?_⟩
    refine xf_map hR c hc ρ ρ' hρ hρF _ _ b (fun x hx => hN x (hb x hx)) (fun x hx => ?_)
      (fun x hx => ?_) (fun x hx => ?_)
    · by_cases h : x = i
      · simp [h]
      · simp [h, hτ x (hb x hx)]
    · simp [ne_of_short hi (hc x), hC x (hb x hx)]
    · simp [ne_of_short hi (wl_long A x), hL x hx]
  | τ, τ', .until i m s b, hN, hτ, hC, hL => by
    have hi : Short A i := hN i (by simp [Node.names])
    have hb : ∀ x ∈ Node.names b, x ∈ Node.names (.until i m s b) := fun x hx => by
      simp [Node.names, hx]
    simp only [Node.xf, Node.map, Node.until.injEq, true_and]
    refine ⟨size_subst_congr m fun x hx => hτ x (by simp [Node.names, hx]),
      ref_xmap hρ s fun x hx => hτ x (by simp [Node.names, hx]), ?_⟩
    refine xf_map hR c hc ρ ρ' hρ hρF _ _ b (fun x hx => hN x (hb x hx)) (fun x hx => ?_)
      (fun x hx => ?_) (fun x hx => ?_)
    · by_cases h : x = i
      · simp [h]
      · simp [h, hτ x (hb x hx)]
    · simp [ne_of_short hi (hc x), hC x (hb x hx)]
    · simp [ne_of_short hi (wl_long A x), hL x hx]
  | τ, τ', .copy d s k, hN, hτ, hC, hL => by
    simp only [Node.xf, Node.map, Node.copy.injEq]
    exact ⟨ref_xmap hρ d fun x hx => hτ x (by simp [Node.names, hx]),
      ref_xmap hρ s fun x hx => hτ x (by simp [Node.names, hx]),
      size_subst_congr k fun x hx => hτ x (by simp [Node.names, hx])⟩
  | τ, τ', .select d k a b, hN, hτ, hC, hL => by
    simp only [Node.xf, Node.map, Node.select.injEq]
    exact ⟨ref_xmap hρ d fun x hx => hτ x (by simp [Node.names, hx]),
      ref_xmap hρ k fun x hx => hτ x (by simp [Node.names, hx]),
      ref_xmap hρ a fun x hx => hτ x (by simp [Node.names, hx]),
      ref_xmap hρ b fun x hx => hτ x (by simp [Node.names, hx])⟩
  | τ, τ', .gather d buf k, hN, hτ, hC, hL => by
    simp only [Node.xf, Node.map, Node.gather.injEq]
    exact ⟨ref_xmap hρ d fun x hx => hτ x (by simp [Node.names, hx]), hρ buf,
      ref_xmap hρ k fun x hx => hτ x (by simp [Node.names, hx])⟩
  | τ, τ', .oracle o ins outs, hN, hτ, hC, hL => by
    simp only [Node.xf, Node.map]
    rw [hR _ _ _ _ _ hρF]
    simp only [List.map_map]
    congr 1
    · refine List.map_congr_left fun ⟨r, k⟩ hm => ?_
      have h1 : ∀ x ∈ refNames r, x ∈ Node.names (.oracle o ins outs) := fun x hx => by
        simp only [Node.names, List.mem_cons, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨(r, k), Or.inl hm, Or.inl hx⟩
      have h2 : ∀ x ∈ k.vars, x ∈ Node.names (.oracle o ins outs) := fun x hx => by
        simp only [Node.names, List.mem_cons, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨(r, k), Or.inl hm, Or.inr hx⟩
      have h3 : r.buf ∈ Node.names (.oracle o ins outs) := h1 _ (by simp [refNames])
      simp only [Function.comp_apply, trip, Prod.mk.injEq]
      refine ⟨ref_xmap hρ r fun x hx => hτ x (h1 x hx),
        size_subst_congr k fun x hx => hτ x (h2 x hx), ?_⟩
      simp [Size.subst, hC _ h3, Ref.rename, Ref.subst]
    · refine List.map_congr_left fun ⟨r, k⟩ hm => ?_
      have h1 : ∀ x ∈ refNames r, x ∈ Node.names (.oracle o ins outs) := fun x hx => by
        simp only [Node.names, List.mem_cons, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨(r, k), Or.inr hm, Or.inl hx⟩
      have h2 : ∀ x ∈ k.vars, x ∈ Node.names (.oracle o ins outs) := fun x hx => by
        simp only [Node.names, List.mem_cons, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨(r, k), Or.inr hm, Or.inr hx⟩
      have h3 : r.buf ∈ Node.names (.oracle o ins outs) := h1 _ (by simp [refNames])
      simp only [Function.comp_apply, trip, Prod.mk.injEq]
      refine ⟨ref_xmap hρ r fun x hx => hτ x (h1 x hx),
        size_subst_congr k fun x hx => hτ x (h2 x hx), ?_⟩
      simp [Size.subst, hC _ h3, Ref.rename, Ref.subst]
  | τ, τ', .invoke s sz bufs, hN, hτ, hC, hL => by
    have hbufs : ∀ b ∈ bufs, b ∈ Node.names (.invoke s sz bufs) := fun b hb => by
      simp [Node.names, hb]
    simp only [Node.xf, Node.map, List.map_append, List.map_map, Node.invoke.injEq, true_and]
    refine ⟨?_, List.map_congr_left fun b _ => hρ b⟩
    congr 1
    · congr 1
      · simp only [wbArgs]
        split
        · rename_i g hg
          have hgm := List.mem_of_find?_eq_some hg
          rw [List.map_map]
          refine List.map_congr_left fun ⟨x, i⟩ hm => ?_
          simp only [Function.comp_apply, List.getElem?_map]
          cases hbi : bufs[i]? with
          | none =>
            have hx : x ∈ g.bufParams := List.fst_mem_of_mem_zipIdx hm
            simp [Size.subst, hL x (GN_of_param hgm hx)]
          | some b =>
            have hb : b ∈ bufs := List.mem_of_getElem? hbi
            simp [Size.subst, hC b (hbufs b hb)]
        · rfl
      · exact List.map_congr_left fun x hx => by simp [Size.subst, hL x hx]
    · exact List.map_congr_left fun p hp => size_subst_congr p fun x hx => hτ x
        (by simp only [Node.names, List.mem_cons, List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inr ⟨p, hp, hx⟩))

theorem xfAll_map (hR : RCommutes R) (c : String → String) (hc : ∀ x, ¬ Short A (c x))
    (ρ ρ' : String → String) (hρ : ∀ b, ρ' (ap ++ b) = ap ++ ρ b)
    (hρF : ∀ x, Fresh ap x → ρ' x = x) :
    ∀ (τ τ' : String → Option Size) (ns : List Node), (∀ x ∈ Node.namesAll ns, Short A x) →
      (∀ x ∈ Node.namesAll ns, τ' x = τ x) →
      (∀ x ∈ Node.namesAll ns, τ' (c x) = some (wexp A (ρ x))) →
      (∀ x ∈ GN A, τ' (wl A x) = some (wexp A x)) →
      Node.mapAll τ' ρ' (Node.xfAll A R (fun x => .var (c x)) (fun x => .var (wl A x)) ns) =
        Node.xfAll A R (wexp A) (wexp A) (Node.mapAll τ ρ ns)
  | _, _, [], _, _, _, _ => rfl
  | τ, τ', n :: ns, hN, hτ, hC, hL => by
    simp only [Node.namesAll, List.mem_append] at hN hτ hC
    simp only [Node.xfAll, Node.mapAll,
      xf_map hR c hc ρ ρ' hρ hρF τ τ' n (fun x hx => hN x (Or.inl hx))
        (fun x hx => hτ x (Or.inl hx)) (fun x hx => hC x (Or.inl hx)) hL,
      xfAll_map hR c hc ρ ρ' hρ hρF τ τ' ns (fun x hx => hN x (Or.inr hx))
        (fun x hx => hτ x (Or.inr hx)) (fun x hx => hC x (Or.inr hx)) hL]
end

end Xf

/-! ### Instantiating a transformed subgraph -/

theorem lookup_map_prefixed' (p : String) (l : List (String × String)) (x : String) :
    (l.map (Prod.map (fun x => p ++ x) fun x => p ++ x)).lookup (p ++ x) =
      (l.lookup x).map (p ++ ·) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, c⟩ := e
    by_cases h : x = a
    · subst h; simp
    · have h1 : (p ++ x == p ++ a) = false := by
        simpa using fun h' => h (String.append_right_inj p |>.mp h')
      have h2 : (x == a) = false := by simpa using h
      simp only [List.map_cons, Prod.map, List.lookup_cons, h1, h2, ih]

theorem renameOf_prefixed' (p : String) (bs cs : List String) (b : String) :
    renameOf ((bs.map (p ++ ·)).zip (cs.map (p ++ ·))) (p ++ b) =
      p ++ renameOf (bs.zip cs) b := by
  simp only [renameOf]
  rw [List.zip_map, lookup_map_prefixed']
  cases (bs.zip cs).lookup b <;> rfl

theorem renameOf_fresh (p : String) (bs cs : List String) (x : String) (hx : Fresh p x) :
    renameOf ((bs.map (p ++ ·)).zip cs) x = x := by
  simp only [renameOf]
  rw [lookup_zip_none]
  · rfl
  · simp only [List.mem_map]
    rintro _ ⟨y, -, rfl⟩
    exact hx.ne_append y

theorem lookup_wb (A : Implementation) (x : String) :
    ∀ (l : List String) (F : String × ℕ → Size) (bufs : List String),
      (∀ y i, F (y, i) = (bufs[i]?.map (wexp A)).getD (wexp A y)) → x ∈ l →
      ((l.map (wb A)).zip (l.zipIdx.map F)).lookup (wb A x) =
        some (wexp A (renameOf (l.zip bufs) x))
  | [], _, _, _, h => by simp at h
  | y :: l, F, bufs, hF, hx => by
    rw [List.zipIdx_cons, List.zipIdx_succ, List.map_cons, List.map_cons, List.map_map,
      List.zip_cons_cons, List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy
      cases bufs <;> simp [hF, renameOf]
    · have hne : (wb A x == wb A y) = false := by simpa using fun e => hxy (wb_inj A _ _ e)
      simp only [hne]
      have hx' : x ∈ l := by simpa [hxy] using hx
      have ih := lookup_wb A x l (F ∘ fun p => (p.1, p.2 + 1)) bufs.tail
        (fun z i => by simp [hF, List.getElem?_tail]) hx'
      have e : (F ∘ fun (p : String × ℕ) => match p with | (a, i) => (a, i + 1)) =
          (F ∘ fun p => (p.1, p.2 + 1)) := rfl
      rw [e, ih]
      cases bufs with
      | nil => simp [renameOf]
      | cons b bs =>
        have h2 : (x == y) = false := by simpa using hxy
        simp [renameOf, List.lookup_cons, h2]

section Inst

variable (A : Implementation)
  (R : String → List (Ref × Size × Size) → List (Ref × Size × Size) → Node)

theorem instantiate_subgraph (hR : RCommutes R) {s : String} {g : Subgraph}
    (hg : A.subgraphs.find? (·.name == s) = some g) (sz : List Size) (bufs : List String) :
    (subgraph A R g).instantiate (wbArgs A (wexp A) (wexp A) s bufs ++ (GN A).map (wexp A) ++ sz)
      (bufs.map (ap ++ ·)) = top A R (g.instantiate sz bufs) := by
  have hgm := List.mem_of_find?_eq_some hg
  have hW : wbArgs A (wexp A) (wexp A) s bufs =
      g.bufParams.zipIdx.map fun (x, i) => (bufs[i]?.map (wexp A)).getD (wexp A x) := by
    simp [wbArgs, hg]
  rw [hW]
  simp only [Subgraph.instantiate, subgraph, top]
  rw [List.zip_append (by simp), List.zip_append (by simp)]
  have hP1 : ∀ x, (∀ y, x ≠ wb A y) →
      ((g.bufParams.map (wb A)).zip (g.bufParams.zipIdx.map fun (x, i) =>
        (bufs[i]?.map (wexp A)).getD (wexp A x))).lookup x = none := fun x h =>
    lookup_zip_none x _ _ (by simp only [List.mem_map]; rintro _ ⟨y, -, rfl⟩; exact h y)
  have hP2 : ∀ x, (∀ y, x ≠ wl A y) →
      (((GN A).map (wl A)).zip ((GN A).map (wexp A))).lookup x = none := fun x h =>
    lookup_zip_none x _ _ (by simp only [List.mem_map]; rintro _ ⟨y, -, rfl⟩; exact h y)
  have hL : ∀ x ∈ GN A, substOf ((g.bufParams.map (wb A)).zip (g.bufParams.zipIdx.map
      fun (x, i) => (bufs[i]?.map (wexp A)).getD (wexp A x)) ++
      ((GN A).map (wl A)).zip ((GN A).map (wexp A)) ++ g.sizeParams.zip sz) (wl A x) =
      some (wexp A x) := by
    intro x hx
    simp only [substOf, List.lookup_append]
    rw [hP1 _ fun y e => wb_ne_wl A y x e.symm,
      lookup_zip_map_inj (wl A) (wl_inj A) (wexp A) x _ hx]
    rfl
  refine xf_map A R hR (fun x => if x ∈ g.bufParams then wb A x else wl A x) ?_ _ _
    (renameOf_prefixed' ap _ _) (fun x hx => renameOf_fresh ap _ _ x hx) _ _ g.body
    (fun x hx => short_of_names (names_of_body hgm hx)) ?_ ?_ hL
  · intro x
    split
    · exact wb_long A x
    · exact wl_long A x
  · intro x hx
    have hs := short_of_names (names_of_body hgm hx)
    simp only [substOf, List.lookup_append]
    rw [hP1 _ fun y => (ne_of_short hs (wb_long A y)).symm,
      hP2 _ fun y => (ne_of_short hs (wl_long A y)).symm]
    rfl
  · intro x hx
    by_cases hb : x ∈ g.bufParams
    · simp only [hb, ite_true, substOf, List.lookup_append]
      rw [lookup_wb A x g.bufParams _ bufs (fun _ _ => rfl) hb]
      rfl
    · simp only [hb, ite_false]
      rw [hL x (GN_of_body hgm hx)]
      have : renameOf (g.bufParams.zip bufs) x = x := by
        simp only [renameOf]
        rw [lookup_zip_none x _ _ fun k hk e => hb (e ▸ hk)]
        rfl
      rw [this]

/-! ### Inlining and expanding commute with the transformation -/

mutual
theorem inline_top (hR : RCommutes R)
    (hR2 : ∀ o ins outs subs, (R o ins outs).inline subs = R o ins outs) :
    ∀ n : Node, (Node.xf A R (wexp A) (wexp A) n).inline (A.subgraphs.map (subgraph A R)) =
      Node.xf A R (wexp A) (wexp A) (n.inline A.subgraphs)
  | .seq ns => by
    simp only [Node.xf, Node.inline, inlineAll_top hR hR2 ns]
  | .parallel i n b => by simp only [Node.xf, Node.inline, inline_top hR hR2 b]
  | .loop i n b => by simp only [Node.xf, Node.inline, inline_top hR hR2 b]
  | .until i m s b => by simp only [Node.xf, Node.inline, inline_top hR hR2 b]
  | .invoke s sz bufs => by
    simp only [Node.xf, Node.inline, List.find?_map]
    have : ((fun g : Subgraph => g.name == s) ∘ subgraph A R) =
        fun g : Subgraph => g.name == s := rfl
    rw [this]
    cases hg : A.subgraphs.find? (·.name == s) with
    | none => simp only [Option.map_none, Node.xf]
    | some g => exact instantiate_subgraph A R hR hg sz bufs
  | .oracle o ins outs => by
    rw [show Node.inline A.subgraphs (.oracle o ins outs) = .oracle o ins outs by
      simp [Node.inline]]
    simp only [Node.xf, hR2]
  | .call .. | .copy .. | .select .. | .gather .. => by
    simp [Node.xf, Node.inline]

theorem inlineAll_top (hR : RCommutes R)
    (hR2 : ∀ o ins outs subs, (R o ins outs).inline subs = R o ins outs) :
    ∀ ns : List Node, Node.inlineAll (A.subgraphs.map (subgraph A R))
        (Node.xfAll A R (wexp A) (wexp A) ns) =
      Node.xfAll A R (wexp A) (wexp A) (Node.inlineAll A.subgraphs ns)
  | [] => rfl
  | n :: ns => by
    simp only [Node.xfAll, Node.inlineAll, inline_top hR hR2 n, inlineAll_top hR hR2 ns]
end

theorem expand_top (hR : RCommutes R)
    (hR2 : ∀ o ins outs subs, (R o ins outs).inline subs = R o ins outs) (n : Node) :
    (top A R n).expand (A.subgraphs.map (subgraph A R)) = top A R (n.expand A.subgraphs) := by
  simp only [top, Node.expand, List.length_map]
  induction (List.range (A.subgraphs.length + 1)) generalizing n with
  | nil => rfl
  | cons k l ih =>
    simp only [List.foldl_cons, inline_top A R hR hR2 n]
    exact ih _

end Inst

/-! ### The handler commutes with substitution and has no `invoke` -/

section Handle

variable (C : Consts) (j : String)

theorem fr_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (b : String) (hb : Fresh ap b) :
    ((fr b).subst τ).rename ρ = fr b := by
  simp [fr, Ref.subst, Ref.rename, Index.subst, hρF b hb]
  rfl

theorem frc_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (b : String) (k : ℕ) (hb : Fresh ap b) :
    ((frc b k).subst τ).rename ρ = frc b k := by
  simp [frc, Ref.subst, Ref.rename, Index.subst, hρF b hb, Size.subst]

theorem frj_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (b : String) (k : ℕ) (hb : Fresh ap b) :
    ((frj b j k).subst (fun x => if x = j then none else τ x)).rename ρ = frj b j k := by
  simp [frj, Ref.subst, Ref.rename, Index.subst, hρF b hb, Size.subst]
  rfl

theorem readQuery_hasInvoke (ins : List (Ref × Size × Size)) :
    (readQuery C ins).hasInvoke = false := by
  unfold readQuery
  simp only [Node.hasInvoke, hasInvokeAll_eq, List.any_append, List.any_map, Bool.or_eq_false_iff,
    List.any_eq_false]
  refine ⟨fun ⟨r, c, w⟩ _ => by simp [Node.hasInvoke], ?_⟩
  split <;> simp [Node.hasInvoke]

theorem writeAnswer_hasInvoke (outs : List (Ref × Size × Size)) (y : Ref) (len : ℕ) (k : Ref) :
    (writeAnswer C outs y len k).hasInvoke = false := by
  unfold writeAnswer
  split
  · rfl
  · simp only [Node.hasInvoke, hasInvokeAll_eq, List.any_cons, List.any_map, Bool.or_eq_false_iff,
      List.any_eq_false]
    exact ⟨trivial, fun ⟨r, c, w⟩ _ => by simp [Node.hasInvoke]⟩

theorem handle_hasInvoke (o : String) (ins outs : List (Ref × Size × Size)) :
    (handle C j o ins outs).hasInvoke = false := by
  unfold handle
  cases o.toNat? with
  | none => rfl
  | some i =>
    simp only
    split_ifs
    · simp only [Node.hasInvoke, hasInvokeAll_eq, List.any_cons, List.any_nil,
        readQuery_hasInvoke, Bool.false_or, Bool.or_false, Bool.or_eq_false_iff]
      constructor
      · unfold answer
        split <;> simp [Node.hasInvoke, hasInvokeAll_eq, writeAnswer_hasInvoke, lookup, challenge]
      · simp [clear, Node.hasInvoke, hasInvokeAll_eq, scratch]
    · rfl

theorem readQuery_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (ins : List (Ref × Size × Size)) :
    (readQuery C ins).map τ ρ = readQuery C (ins.map (trip τ ρ)) := by
  have hk := fr_map (τ := τ) hρF "r.k" (by decide)
  have hq := fr_map (τ := τ) hρF "r.q" (by decide)
  unfold readQuery
  simp only [Node.map, mapAll_eq_map, List.map_append, List.map_map, ← List.map_drop]
  congr 1
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.map_congr_left fun ⟨r, c, w⟩ _ => ?_
    simp [Node.map, trip, hk, hq, Size.subst]
  · rcases ins with _ | ⟨⟨r, c, w⟩, _ | ⟨⟨r', c', w'⟩, rest⟩⟩ <;>
      simp [Node.map, trip, hk, hq, Size.subst]

theorem writeAnswer_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (outs : List (Ref × Size × Size)) (y : Ref) (len : ℕ)
    (k : Ref) (hy : (y.subst τ).rename ρ = y) (hk : (k.subst τ).rename ρ = k) :
    (writeAnswer C outs y len k).map τ ρ = writeAnswer C (outs.map (trip τ ρ)) y len k := by
  have hl := fr_map (τ := τ) hρF "r.l" (by decide)
  cases outs with
  | nil => rfl
  | cons t rest =>
    obtain ⟨r, c, w⟩ := t
    simp only [writeAnswer, Node.map, mapAll_eq_map, List.map_cons, List.map_map]
    congr 2
    · simp [trip, hy, hk, hl, Size.subst]
    · refine List.map_congr_left fun ⟨r, c, w⟩ _ => ?_
      simp [Node.map, trip, hl, Size.subst]

theorem lookup_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) : (lookup C j).map τ ρ = lookup C j := by
  simp (disch := decide) [lookup, Node.map, mapAll_eq_map, fr_map hρF, frj_map j hρF, Size.subst]

theorem challenge_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) : (challenge C).map τ ρ = challenge C := by
  simp (disch := decide) [challenge, Node.map, mapAll_eq_map, fr_map hρF, frc_map hρF,
    Size.subst]

theorem clear_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) : (clear C).map τ ρ = clear C := by
  simp (disch := decide) [clear, scratch, cbuf, Node.map, mapAll_eq_map, fr_map hρF, Size.subst]

theorem answer_map {τ : String → Option Size} {ρ : String → String}
    (hρF : ∀ x, Fresh ap x → ρ x = x) (i : ℕ) (outs : List (Ref × Size × Size)) :
    (answer C j i outs).map τ ρ = answer C j i (outs.map (trip τ ρ)) := by
  have h := fun b (hb : Fresh ap b) => fr_map (τ := τ) hρF b hb
  unfold answer
  split
  · simp only [Node.map, mapAll_eq_map, List.map_cons, List.map_nil, lookup_map C j hρF,
      writeAnswer_map C hρF _ _ _ _ (h "r.a" (by decide)) (h "r.Vn" (by decide))]
  · exact writeAnswer_map C hρF _ _ _ _ (h _ (by decide)) (h _ (by decide))
  · simp only [Node.map, mapAll_eq_map, List.map_cons, List.map_nil, challenge_map C hρF,
      writeAnswer_map C hρF _ _ _ _ (h "r.a" (by decide)) (h "r.al" (by decide))]
  · exact writeAnswer_map C hρF _ _ _ _ (h _ (by decide)) (h _ (by decide))

theorem handle_commutes : RCommutes (handle C j) := by
  intro o ins outs τ ρ hρF
  unfold handle
  cases o.toNat? with
  | none => simp [Node.map]
  | some i =>
    simp only
    split_ifs
    · simp only [Node.map, mapAll_eq_map, List.map_cons, List.map_nil, readQuery_map C hρF,
        answer_map C j hρF, clear_map C hρF]
    · simp [Node.map]

theorem handle_inline (o : String) (ins outs : List (Ref × Size × Size)) (subs : List Subgraph) :
    (handle C j o ins outs).inline subs = handle C j o ins outs :=
  inline_of_hasInvoke' subs _ (handle_hasInvoke C j o ins outs)

end Handle

theorem setup_hasInvoke (C : Consts) (A : Implementation) (j : String) (ins : List String) (shapes : List (ℕ × ℕ)) :
    (setup C A j ins shapes).hasInvoke = false := by
  simp only [setup, Node.hasInvoke, hasInvokeAll_eq, List.any_append]
  simp only [fillInputs]
  split <;> simp [Node.hasInvoke]

/-! ### The body of the reduction -/

theorem body_rgraph (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)
    (_ha : a ∈ A.algorithms) :
    (rgraph C A kA a).body (mainAlg C A kA a) =
      .seq [setup C A (jv A) a.inputs (Program.shapes A kA a.inputs),
        top A (handle C (jv A)) (A.body a)] := by
  simp only [Implementation.body, rgraph, mainAlg, Node.expand_seq, List.map_cons, List.map_nil,
    Node.expand_of_hasInvoke (setup_hasInvoke ..),
    expand_top A _ (handle_commutes C (jv A)) (handle_inline C (jv A))]

end SigabaNeo.Examples.Regev.Red
