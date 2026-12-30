import SigabaNeoStd.Circuit.OracleXf.Expand
import SigabaNeoStd.Circuit.RenameCost
import SigabaNeoStd.Circuit.Cost

/-!
# Costs of the oracle transformation: basic facts

Facts shared by the cost bounds of `SigabaNeo.Circuit.OracleXf`
(`SigabaNeoStd.Circuit.OracleXf.Cost`), for any replacement `R`.

* the values of `Size.plus`, `Size.times` and `Size.sum`, and list helpers;
* `OracleXf.Short A x`: `x` is shorter than the prefix `pre A`; every name of `A` is short, the width
  parameters `wb A x`, `wl A x` and the variable `jv A` are not;
* `Cost.Inv S k n`: every loop variable of `n` satisfies `S`, and every oracle node of `n` has at
  most `k` regions. It holds for the expanded bodies of `A` with `S = Short A` and
  `k = descLen A` (`Cost.inv_body`);
* every name of `A` is at most `descLen A` long, and `pre A` at most `descLen A + 1`
  (`Cost.names_length`, `Cost.pre_length`).
-/

namespace SigabaNeo.Circuit.OracleXf.Cost

open SigabaNeo.Circuit SigabaNeo.Program

/-! ### List helpers -/

theorem refsAll_eq (ns : List Node) : Node.refsAll ns = ns.flatMap Node.refs := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [Node.refsAll, ih]

theorem exactWorkAll_eq (impl : Implementation) (κ : ℕ) (ns : List Node) (env : String → ℕ) :
    exactWorkAll impl κ ns env = (ns.map fun n => exactWork impl κ n env).sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [exactWorkAll, ih]

theorem nodeLenAll_eq (ns : List Node) : nodeLenAll ns = (ns.map nodeLen).sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [nodeLenAll, ih]

theorem namesAll_eq (ns : List Node) : Node.namesAll ns = ns.flatMap Node.names := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [Node.namesAll, ih]

theorem xfAll_eq (A : Implementation) (R : String → List (Ref × Size × Size) →
    List (Ref × Size × Size) → Node) (ctx ctxL : String → Size) (ns : List Node) :
    Node.xfAll A R ctx ctxL ns = ns.map (Node.xf A R ctx ctxL) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [Node.xfAll, ih]

theorem sum_le_len_mul {α : Type} (f : α → ℕ) (c : ℕ) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp)
    have h2 := sum_le_len_mul f c l (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem sum_range_le (n c : ℕ) (f : ℕ → ℕ) (h : ∀ k < n, f k ≤ c) :
    ((List.range n).map f).sum ≤ n * c := by
  have := sum_le_len_mul f c (List.range n) (fun k hk => h k (List.mem_range.mp hk))
  simpa using this

theorem sum_map_mono {α : Type} (f g : α → ℕ) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp)
    have h2 := sum_map_mono f g l (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ### The invariant of the expanded body -/

mutual
/-- Every loop variable satisfies `S`, and every oracle node has at most `k` regions. -/
def Inv (S : String → Prop) (k : ℕ) : Node → Prop
  | .seq ns => InvAll S k ns
  | .parallel i _ b | .loop i _ b | .until i _ _ b => S i ∧ Inv S k b
  | .oracle _ ins outs => ins.length + outs.length ≤ k
  | .call .. | .copy .. | .select .. | .gather .. | .invoke .. => True

/-- `Inv` of every node of a list. -/
def InvAll (S : String → Prop) (k : ℕ) : List Node → Prop
  | [] => True
  | n :: ns => Inv S k n ∧ InvAll S k ns
end

theorem invAll_iff (S : String → Prop) (k : ℕ) (ns : List Node) :
    InvAll S k ns ↔ ∀ n ∈ ns, Inv S k n := by
  induction ns with
  | nil => simp [InvAll]
  | cons n ns ih => simp [InvAll, ih]

mutual
theorem inv_map (S : String → Prop) (k : ℕ) :
    ∀ (n : Node) (σ : String → Option Size) (ρ : String → String), Inv S k n →
      Inv S k (n.map σ ρ)
  | .seq ns, σ, ρ, h => by
    simp only [Node.map, Inv] at h ⊢; exact invAll_map S k ns σ ρ h
  | .parallel i n b, σ, ρ, h => by
    simp only [Node.map, Inv] at h ⊢; exact ⟨h.1, inv_map S k b _ ρ h.2⟩
  | .loop i n b, σ, ρ, h => by
    simp only [Node.map, Inv] at h ⊢; exact ⟨h.1, inv_map S k b _ ρ h.2⟩
  | .until i m s b, σ, ρ, h => by
    simp only [Node.map, Inv] at h ⊢; exact ⟨h.1, inv_map S k b _ ρ h.2⟩
  | .oracle o ins outs, σ, ρ, h => by
    simp only [Node.map, Inv, List.length_map] at h ⊢; exact h
  | .call .., _, _, _ | .copy .., _, _, _ | .select .., _, _, _ | .gather .., _, _, _
  | .invoke .., _, _, _ => by simp [Node.map, Inv]

theorem invAll_map (S : String → Prop) (k : ℕ) :
    ∀ (ns : List Node) (σ : String → Option Size) (ρ : String → String), InvAll S k ns →
      InvAll S k (Node.mapAll σ ρ ns)
  | [], _, _, _ => by simp [Node.mapAll, InvAll]
  | n :: ns, σ, ρ, h => by
    simp only [Node.mapAll, InvAll] at h ⊢
    exact ⟨inv_map S k n σ ρ h.1, invAll_map S k ns σ ρ h.2⟩
end

mutual
theorem inv_inline (S : String → Prop) (k : ℕ) (subs : List Subcircuit)
    (hs : ∀ g ∈ subs, Inv S k g.body) :
    ∀ n : Node, Inv S k n → Inv S k (n.inline subs)
  | .seq ns, h => by
    simp only [Node.inline, Inv] at h ⊢; exact invAll_inline S k subs hs ns h
  | .parallel i n b, h => by
    simp only [Node.inline, Inv] at h ⊢; exact ⟨h.1, inv_inline S k subs hs b h.2⟩
  | .loop i n b, h => by
    simp only [Node.inline, Inv] at h ⊢; exact ⟨h.1, inv_inline S k subs hs b h.2⟩
  | .until i m s b, h => by
    simp only [Node.inline, Inv] at h ⊢; exact ⟨h.1, inv_inline S k subs hs b h.2⟩
  | .invoke s sz bufs, _ => by
    simp only [Node.inline]
    split
    · rename_i g hg
      exact inv_map S k _ _ _ (hs g (List.mem_of_find?_eq_some hg))
    · simp [Inv]
  | .call .., h | .copy .., h | .select .., h | .gather .., h | .oracle .., h => by
    simpa [Node.inline] using h

theorem invAll_inline (S : String → Prop) (k : ℕ) (subs : List Subcircuit)
    (hs : ∀ g ∈ subs, Inv S k g.body) :
    ∀ ns : List Node, InvAll S k ns → InvAll S k (Node.inlineAll subs ns)
  | [], _ => by simp [Node.inlineAll, InvAll]
  | n :: ns, h => by
    simp only [Node.inlineAll, InvAll] at h ⊢
    exact ⟨inv_inline S k subs hs n h.1, invAll_inline S k subs hs ns h.2⟩
end

theorem inv_expand (S : String → Prop) (k : ℕ) (subs : List Subcircuit)
    (hs : ∀ g ∈ subs, Inv S k g.body) (n : Node) (h : Inv S k n) :
    Inv S k (n.expand subs) := by
  unfold Node.expand
  generalize List.range (subs.length + 1) = l
  induction l generalizing n with
  | nil => exact h
  | cons _ l ih => exact ih _ (inv_inline S k subs hs n h)

theorem one_le_refLen' (r : Ref) : 1 ≤ refLen r := by simp [refLen]; omega

theorem regions_le_sum (l : List (Ref × Size)) :
    l.length ≤ (l.map fun (r, c) => refLen r + sizeLen c).sum := by
  induction l with
  | nil => simp
  | cons rc l ih =>
    obtain ⟨r, c⟩ := rc
    have := one_le_refLen' r
    simp only [List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

mutual
theorem inv_of_len (S : String → Prop) (k : ℕ) :
    ∀ n : Node, (∀ x ∈ Node.names n, S x) → nodeLen n ≤ k → Inv S k n
  | .seq ns, hS, hk => by
    simp only [Node.names, nodeLen, Inv] at hS hk ⊢
    exact invAll_of_len S k ns hS (by omega)
  | .parallel i n b, hS, hk => by
    simp only [Node.names, nodeLen, Inv, List.mem_cons, List.mem_append] at hS hk ⊢
    exact ⟨hS i (by simp), inv_of_len S k b (fun x hx => hS x (by simp [hx])) (by omega)⟩
  | .loop i n b, hS, hk => by
    simp only [Node.names, nodeLen, Inv, List.mem_cons, List.mem_append] at hS hk ⊢
    exact ⟨hS i (by simp), inv_of_len S k b (fun x hx => hS x (by simp [hx])) (by omega)⟩
  | .until i m s b, hS, hk => by
    simp only [Node.names, nodeLen, Inv, List.mem_cons, List.mem_append] at hS hk ⊢
    exact ⟨hS i (by simp), inv_of_len S k b (fun x hx => hS x (by simp [hx])) (by omega)⟩
  | .oracle o ins outs, _, hk => by
    simp only [nodeLen, Inv] at hk ⊢
    have := regions_le_sum (ins ++ outs)
    simp only [List.length_append] at this
    omega
  | .call .., _, _ | .copy .., _, _ | .select .., _, _ | .gather .., _, _
  | .invoke .., _, _ => by simp [Inv]

theorem invAll_of_len (S : String → Prop) (k : ℕ) :
    ∀ ns : List Node, (∀ x ∈ Node.namesAll ns, S x) → nodeLenAll ns ≤ k → InvAll S k ns
  | [], _, _ => by simp [InvAll]
  | n :: ns, hS, hk => by
    simp only [Node.namesAll, nodeLenAll, InvAll, List.mem_append] at hS hk ⊢
    exact ⟨inv_of_len S k n (fun x hx => hS x (Or.inl hx)) (by omega),
      invAll_of_len S k ns (fun x hx => hS x (Or.inr hx)) (by omega)⟩
end

theorem nodeLen_le_subcircuitsLen {gs : List Subcircuit} {g : Subcircuit} (h : g ∈ gs) :
    nodeLen g.body ≤ subcircuitsLen gs := by
  induction gs with
  | nil => simp at h
  | cons b gs ih =>
    simp only [subcircuitsLen, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- The expanded body of an algorithm of `A` satisfies the invariant: its loop variables are
names of `A`, and its oracle nodes have at most `descLen A` regions. -/
theorem inv_body (A : Implementation) {a : Algorithm} (ha : a ∈ A.algorithms) :
    Inv (Short A) (descLen A) (A.body a) := by
  have hD := descLen_eq A
  refine inv_expand _ _ _ (fun g hg => inv_of_len _ _ _ (fun x hx => short_of_names
    (names_of_body hg hx)) ?_) _ (inv_of_len _ _ _ (fun x hx => short_of_names ?_) ?_)
  · have := nodeLen_le_subcircuitsLen hg; omega
  · simp only [names, List.mem_append, List.mem_flatMap, List.mem_cons]
    exact Or.inr ⟨a, ha, by simp [hx]⟩
  · have := nodeLen_le_algorithmsLen ha; omega

/-! ### Names of the adversary -/

theorem vars_len : ∀ (e : Size), ∀ x ∈ e.vars, x.length < sizeLen e
  | .const _, x, h | .kappa, x, h => by simp [Size.vars] at h
  | .var y, x, h => by simp only [Size.vars, List.mem_singleton] at h; subst h; simp [sizeLen]
  | .add a b, x, h | .mul a b, x, h => by
    simp only [Size.vars, List.mem_append] at h
    rcases h with h | h
    · have := vars_len a x h; simp [sizeLen]; omega
    · have := vars_len b x h; simp [sizeLen]; omega
  | .clog2 a, x, h | .pow2 a, x, h | .nthRoot _ a, x, h => by
    simp only [Size.vars] at h
    have := vars_len a x h; simp [sizeLen]; omega

theorem vars_count : ∀ (e : Size), e.vars.length ≤ sizeLen e
  | .const _ | .kappa => by simp [Size.vars]
  | .var y => by simp [Size.vars, sizeLen]
  | .add a b | .mul a b => by
    have := vars_count a; have := vars_count b
    simp only [Size.vars, List.length_append, sizeLen]; omega
  | .clog2 a | .pow2 a | .nthRoot _ a => by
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

section Circuit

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
    · simp only [subcircuitsLen]; omega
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
  have : (GN A).length ≤ subcircuitsLen A.subcircuits := by
    unfold GN subcircuitsLen
    refine flatMap_count _ _ _ fun g _ => ?_
    have := names_count g.body
    have := strs_count (g.sizeParams ++ g.bufParams)
    simp only [List.length_append, List.map_append, List.sum_append] at this ⊢
    omega
  omega

theorem bufParams_length {g : Subcircuit} (hg : g ∈ A.subcircuits) :
    g.bufParams.length ≤ descLen A := by
  rw [descLen_eq]
  have h1 : g.bufParams.length ≤ 1 + g.name.length + nodeLen g.body +
      ((g.sizeParams ++ g.bufParams).map (1 + ·.length)).sum := by
    have := strs_count (g.sizeParams ++ g.bufParams)
    simp only [List.length_append] at this
    omega
  have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun g : Subcircuit =>
    1 + g.name.length + nodeLen g.body + ((g.sizeParams ++ g.bufParams).map (1 + ·.length)).sum) hg)
  simp only [subcircuitsLen]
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

end Circuit

end SigabaNeo.Circuit.OracleXf.Cost
