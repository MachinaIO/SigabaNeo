import SigabaNeoStd.Examples.Regev.ReductionState
import SigabaNeoStd.Machines.Graph.RenameCost

/-!
# The cost of the reduction: basic facts

Facts shared by the parts of the proof of `Red.CostGoal`
(`SigabaNeoStd.Examples.Regev.ReductionCostBound`):

* the values of `Size.plus`, `Size.times` and `Size.sum`;
* the steps of an implementation, bounded through its `tight` field only (`Red.steps_le`), by a
  constant `Red.Ct op` chosen from that field;
* `Red.Inv S k n`: every loop variable of `n` satisfies `S`, and every oracle node of `n` has at
  most `k` regions. It holds for the bodies of `A` (`Red.inv_of_len`) and is kept by the
  expansion of subgraphs (`Red.inv_expand`).
-/

namespace SigabaNeo.Examples.Regev.Red

open SigabaNeo.Graph SigabaNeo.Program

/-! ### Values of size expressions -/

theorem size_beq_const (a : Size) (k : ℕ) (h : (a == Size.const k) = true) : a = .const k := by
  cases a with
  | const n =>
    have : (Size.const n == Size.const k) = (n == k) := rfl
    rw [this] at h; simp at h; rw [h]
  | _ => exact absurd h (by intro h; cases h)

@[simp] theorem eval_plus (κ : ℕ) (env : String → ℕ) (a b : Size) :
    (Size.plus a b).eval κ env = a.eval κ env + b.eval κ env := by
  unfold Size.plus
  split
  · rename_i h; rw [size_beq_const a 0 h]; simp [Size.eval]
  · split
    · rename_i _ h; rw [size_beq_const b 0 h]; simp [Size.eval]
    · rfl

@[simp] theorem eval_times (κ : ℕ) (env : String → ℕ) (a b : Size) :
    (Size.times a b).eval κ env = a.eval κ env * b.eval κ env := by
  unfold Size.times
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [size_beq_const a 0 h]; simp [Size.eval]
    · rw [size_beq_const b 0 h]; simp [Size.eval]
  · split
    · rename_i _ h; rw [size_beq_const a 1 h]; simp [Size.eval]
    · split
      · rename_i _ _ h; rw [size_beq_const b 1 h]; simp [Size.eval]
      · rfl

theorem eval_foldl_plus (κ : ℕ) (env : String → ℕ) :
    ∀ (l : List Size) (a : Size),
      (l.foldl Size.plus a).eval κ env = a.eval κ env + (l.map (·.eval κ env)).sum
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [eval_foldl_plus κ env l, eval_plus]; omega

@[simp] theorem eval_sum (κ : ℕ) (env : String → ℕ) (l : List Size) :
    (Size.sum l).eval κ env = (l.map (·.eval κ env)).sum := by
  simp [Size.sum, eval_foldl_plus, Size.eval]

@[simp] theorem eval_zero' (κ : ℕ) (env : String → ℕ) : (0 : Size).eval κ env = 0 := rfl
@[simp] theorem eval_one' (κ : ℕ) (env : String → ℕ) : (1 : Size).eval κ env = 1 := rfl

@[simp] theorem raw_resolve (impl : Implementation) (e : Size) : (raw impl).resolve e = e := rfl

/-! ### Steps of implementations -/

/-- The constant of the `tight` field of the implementation of `op`. -/
noncomputable def Ct (op : Op) : ℕ := Classical.choose op.impl.tight

theorem steps_le (op : Op) (pv : List ℕ) (h : pv.length = op.ir.params.length) :
    op.impl.steps pv ≤ Ct op * (op.impl.cost.eval 0 (op.ir.env pv) + 1) :=
  ((Classical.choose_spec op.impl.tight).2 pv h).1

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
theorem inv_inline (S : String → Prop) (k : ℕ) (subs : List Subgraph)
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

theorem invAll_inline (S : String → Prop) (k : ℕ) (subs : List Subgraph)
    (hs : ∀ g ∈ subs, Inv S k g.body) :
    ∀ ns : List Node, InvAll S k ns → InvAll S k (Node.inlineAll subs ns)
  | [], _ => by simp [Node.inlineAll, InvAll]
  | n :: ns, h => by
    simp only [Node.inlineAll, InvAll] at h ⊢
    exact ⟨inv_inline S k subs hs n h.1, invAll_inline S k subs hs ns h.2⟩
end

theorem inv_expand (S : String → Prop) (k : ℕ) (subs : List Subgraph)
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

theorem nodeLen_le_subgraphsLen {gs : List Subgraph} {g : Subgraph} (h : g ∈ gs) :
    nodeLen g.body ≤ subgraphsLen gs := by
  induction gs with
  | nil => simp at h
  | cons b gs ih =>
    simp only [subgraphsLen, List.map_cons, List.sum_cons] at ih ⊢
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
  · have := nodeLen_le_subgraphsLen hg; omega
  · simp only [names, List.mem_append, List.mem_flatMap, List.mem_cons]
    exact Or.inr ⟨a, ha, by simp [hx]⟩
  · have := nodeLen_le_algorithmsLen ha; omega

end SigabaNeo.Examples.Regev.Red
