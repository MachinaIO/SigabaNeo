import SigabaNeoStd.Circuit.Rename

/-!
# Costs of renamed circuits

Renaming buffers keeps the exact work (`exactWork_prefixed`) and moves the charges of the queries
with the oracle names (`charges_prefixed`); it grows description lengths by at most a factor
`1 + p.length + L`, where `L` bounds the growth of an oracle name (`nodeLen_prefixed_le`,
`descLen_prefixed_le`).
-/

namespace SigabaNeo.Program

open Circuit

/-- The description length of the named sizes of a circuit (the first summand of `descLen`). -/
def sizesLen (ss : List (String × Size)) : ℕ := (ss.map fun (x, e) => 1 + x.length + sizeLen e).sum

/-- The description length of a list of buffers (the second summand of `descLen`). -/
def buffersLen (bs : List Buffer) : ℕ :=
  (bs.map fun b => 1 + b.name.length + sizeLen b.length + sizeLen b.width).sum

/-- The description length of a list of subcircuits (the third summand of `descLen`). -/
def subcircuitsLen (gs : List Subcircuit) : ℕ :=
  (gs.map fun g => 1 + g.name.length + nodeLen g.body +
    ((g.sizeParams ++ g.bufParams).map (1 + ·.length)).sum).sum

/-- The description length of a list of algorithms (the last summand of `descLen`). -/
def algorithmsLen (as : List Algorithm) : ℕ :=
  (as.map fun a => 1 + a.name.length + nodeLen a.body +
    ((a.inputs ++ a.outputs).map (1 + ·.length)).sum).sum

/-! ### Helpers -/

theorem resolve_eq {R A : Implementation} (hs : R.sizes = A.sizes) : R.resolve = A.resolve := by
  funext e; simp [Implementation.resolve, hs]

theorem widthOf_prefixed {R A : Implementation} {p : String} (hR : HostsBuffers R A p)
    (hs : R.sizes = A.sizes) (b : String) : R.widthOf (p ++ b) = A.widthOf b := by
  simp only [Implementation.widthOf, hR b, resolve_eq hs]
  cases A.buffer? b <;> rfl

theorem lengthOf_prefixed {R A : Implementation} {p : String} (hR : HostsBuffers R A p)
    (hs : R.sizes = A.sizes) (b : String) : R.lengthOf (p ++ b) = A.lengthOf b := by
  simp only [Implementation.lengthOf, hR b, resolve_eq hs]
  cases A.buffer? b <;> rfl

theorem widthAt_prefixed {R A : Implementation} {p : String} (hR : HostsBuffers R A p)
    (κ : ℕ) (env : String → ℕ) (r : Ref) : widthAt R κ env (r.prefixed p) = widthAt A κ env r := by
  simp only [widthAt, Ref.prefixed, hR r.buf]
  cases A.buffer? r.buf <;> rfl

mutual
theorem refs_prefixed (p : String) (orc : String → String) :
    ∀ n : Node, (n.prefixed p orc).refs = n.refs.map (Ref.prefixed p)
  | .call .. => by simp [Node.prefixed, Node.refs]
  | .seq ns => by simp [Node.prefixed, Node.refs, refsAll_prefixed p orc ns]
  | .parallel _ _ b => by simp [Node.prefixed, Node.refs, refs_prefixed p orc b]
  | .loop _ _ b => by simp [Node.prefixed, Node.refs, refs_prefixed p orc b]
  | .until _ _ _ b => by simp [Node.prefixed, Node.refs, refs_prefixed p orc b]
  | .copy .. => by simp [Node.prefixed, Node.refs]
  | .select .. => by simp [Node.prefixed, Node.refs]
  | .gather .. => by simp [Node.prefixed, Node.refs]
  | .oracle .. => by simp [Node.prefixed, Node.refs, Function.comp_def]
  | .invoke .. => by simp [Node.prefixed, Node.refs]
theorem refsAll_prefixed (p : String) (orc : String → String) :
    ∀ ns : List Node,
      Node.refsAll (Node.prefixedAll p orc ns) = (Node.refsAll ns).map (Ref.prefixed p)
  | [] => by simp [Node.prefixedAll, Node.refsAll]
  | n :: ns => by
    simp [Node.prefixedAll, Node.refsAll, refs_prefixed p orc n, refsAll_prefixed p orc ns]
end

theorem callGlue_eq {R A : Implementation} (hs : R.sizes = A.sizes) (op : Op) (ps : List Size) :
    R.callGlue op ps = A.callGlue op ps := by
  simp [Implementation.callGlue, resolve_eq hs]

theorem leafGlue_prefixed {R A : Implementation} {p : String} (orc : String → String)
    (hR : HostsBuffers R A p) (hs : R.sizes = A.sizes) (n : Node) :
    leafGlue R (n.prefixed p orc) = leafGlue A n := by
  cases n <;> simp [Node.prefixed, leafGlue, Ref.prefixed, callGlue_eq hs, widthOf_prefixed hR hs,
    lengthOf_prefixed hR hs, resolve_eq hs, Function.comp_def]

theorem roundGlue_prefixed {R A : Implementation} {p : String} (orc : String → String)
    (hR : HostsBuffers R A p) (hs : R.sizes = A.sizes) (i : String) (n : Size) (b : Node) :
    roundGlue R i n (b.prefixed p orc) = roundGlue A i n b := by
  simp [roundGlue, refs_prefixed, Ref.prefixed, widthOf_prefixed hR hs,
    lengthOf_prefixed hR hs, resolve_eq hs, Function.comp_def]

mutual
theorem exactWork_prefixed' {R A : Implementation} {p : String} (orc : String → String)
    (hR : HostsBuffers R A p) (hs : R.sizes = A.sizes) (κ : ℕ) :
    ∀ (n : Node) (env : String → ℕ), exactWork R κ (n.prefixed p orc) env = exactWork A κ n env
  | .call op ps ins outs, env => by
    have := leafGlue_prefixed (R := raw R) (A := raw A) orc hR rfl (.call op ps ins outs)
    simp only [Node.prefixed] at this
    simp only [Node.prefixed, exactWork, this]
  | .seq ns, env => by
    simp only [Node.prefixed, exactWork]; exact exactWorkAll_prefixed' orc hR hs κ ns env
  | .parallel i n b, env => by
    simp only [Node.prefixed, exactWork, exactWork_prefixed' orc hR hs κ b,
      roundGlue_prefixed (R := raw R) (A := raw A) orc hR rfl]
  | .loop i n b, env => by
    simp only [Node.prefixed, exactWork, exactWork_prefixed' orc hR hs κ b,
      roundGlue_prefixed (R := raw R) (A := raw A) orc hR rfl]
  | .until i m s b, env => by
    have h := roundGlue_prefixed (R := raw R) (A := raw A) orc hR rfl i m (.seq [b, .copy s s 1])
    simp only [Node.prefixed, Node.prefixedAll] at h
    simp only [Node.prefixed, exactWork, exactWork_prefixed' orc hR hs κ b, h]
  | .copy d s c, env => by
    have := leafGlue_prefixed (R := raw R) (A := raw A) orc hR rfl (.copy d s c)
    simp only [Node.prefixed] at this; simp only [Node.prefixed, exactWork, this]
  | .select d c a b, env => by
    have := leafGlue_prefixed (R := raw R) (A := raw A) orc hR rfl (.select d c a b)
    simp only [Node.prefixed] at this; simp only [Node.prefixed, exactWork, this]
  | .gather d b x, env => by
    have := leafGlue_prefixed (R := raw R) (A := raw A) orc hR rfl (.gather d b x)
    simp only [Node.prefixed] at this; simp only [Node.prefixed, exactWork, this]
  | .oracle o ins outs, env => by
    have := leafGlue_prefixed (R := raw R) (A := raw A) orc hR rfl (.oracle o ins outs)
    simp only [Node.prefixed] at this; simp only [Node.prefixed, exactWork, this]
  | .invoke s sz bufs, env => by
    have := leafGlue_prefixed (R := raw R) (A := raw A) orc hR rfl (.invoke s sz bufs)
    simp only [Node.prefixed] at this; simp only [Node.prefixed, exactWork, this]
theorem exactWorkAll_prefixed' {R A : Implementation} {p : String} (orc : String → String)
    (hR : HostsBuffers R A p) (hs : R.sizes = A.sizes) (κ : ℕ) :
    ∀ (ns : List Node) (env : String → ℕ),
      exactWorkAll R κ (Node.prefixedAll p orc ns) env = exactWorkAll A κ ns env
  | [], env => by simp only [Node.prefixedAll, exactWorkAll]
  | n :: ns, env => by
    simp only [Node.prefixedAll, exactWorkAll, exactWork_prefixed' orc hR hs κ n,
      exactWorkAll_prefixed' orc hR hs κ ns]
end

mutual
theorem charges_prefixed' {R A : Implementation} {p : String} (orc : String → String)
    (hR : HostsBuffers R A p) (κ : ℕ) (ch : String → ℕ → ℕ) :
    ∀ (n : Node) (env : String → ℕ),
      charges R κ ch (n.prefixed p orc) env = charges A κ (fun o => ch (orc o)) n env
  | .seq ns, env => by
    simp only [Node.prefixed, charges]; exact chargesAll_prefixed' orc hR κ ch ns env
  | .parallel i n b, env => by
    simp only [Node.prefixed, charges, charges_prefixed' orc hR κ ch b]
  | .loop i n b, env => by
    simp only [Node.prefixed, charges, charges_prefixed' orc hR κ ch b]
  | .until i m s b, env => by
    simp only [Node.prefixed, charges, charges_prefixed' orc hR κ ch b]
  | .oracle o ins outs, env => by
    cases ins with
    | nil => simp [Node.prefixed, charges]
    | cons rc ins => simp [Node.prefixed, charges, widthAt_prefixed hR]
  | .call .., env | .copy .., env | .select .., env | .gather .., env | .invoke .., env => by
    simp only [Node.prefixed, charges]
theorem chargesAll_prefixed' {R A : Implementation} {p : String} (orc : String → String)
    (hR : HostsBuffers R A p) (κ : ℕ) (ch : String → ℕ → ℕ) :
    ∀ (ns : List Node) (env : String → ℕ),
      chargesAll R κ ch (Node.prefixedAll p orc ns) env =
        chargesAll A κ (fun o => ch (orc o)) ns env
  | [], env => by simp only [Node.prefixedAll, chargesAll]
  | n :: ns, env => by
    simp only [Node.prefixedAll, chargesAll, charges_prefixed' orc hR κ ch n,
      chargesAll_prefixed' orc hR κ ch ns]
end

mutual
theorem ops_prefixed' (p : String) (orc : String → String) :
    ∀ n : Node, (n.prefixed p orc).ops = n.ops
  | .seq ns => by simp only [Node.prefixed, Node.ops]; exact opsAll_prefixed' p orc ns
  | .parallel _ _ b | .loop _ _ b | .until _ _ _ b => by
    simp only [Node.prefixed, Node.ops, ops_prefixed' p orc b]
  | .call .. | .copy .. | .select .. | .gather .. | .oracle .. | .invoke .. => by
    simp only [Node.prefixed, Node.ops]
theorem opsAll_prefixed' (p : String) (orc : String → String) :
    ∀ ns : List Node, Node.opsAll (Node.prefixedAll p orc ns) = Node.opsAll ns
  | [] => rfl
  | n :: ns => by
    simp only [Node.prefixedAll, Node.opsAll, ops_prefixed' p orc n, opsAll_prefixed' p orc ns]
end

theorem sum_map_le_mul {α : Type} (K : ℕ) (f g : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ K * g a) → (l.map f).sum ≤ K * (l.map g).sum
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have h1 := h a (by simp)
    have h2 := sum_map_le_mul K f g l (fun b hb => h b (by simp [hb]))
    omega

theorem le_mul_of_le_add {x x' d K : ℕ} (hx : 1 ≤ x) (h : x' ≤ x + d) (hK : 1 + d ≤ K) :
    x' ≤ K * x := by
  have h1 : (1 + d) * x ≤ K * x := Nat.mul_le_mul_right x hK
  have h2 : d ≤ d * x := Nat.le_mul_of_pos_right d hx
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem bump {X X' K d j : ℕ} (hK : 1 + d ≤ K) (hX : j ≤ X) (h : X' ≤ X + d * j) :
    X' ≤ K * X := by
  have h1 : (1 + d) * X ≤ K * X := Nat.mul_le_mul_right X hK
  have h2 : d * j ≤ d * X := Nat.mul_le_mul_left d hX
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem add_le_mul_add {a a' b b' K : ℕ} (ha : a' ≤ K * a) (hb : b' ≤ K * b) :
    a' + b' ≤ K * (a + b) := by rw [Nat.mul_add]; omega

theorem self_le_mul {a K : ℕ} (hK : 1 ≤ K) : a ≤ K * a := Nat.le_mul_of_pos_left a hK

theorem refLen_prefixed (p : String) (r : Ref) : refLen (r.prefixed p) = refLen r + p.length := by
  simp [refLen, Ref.prefixed, String.length_append]; omega

theorem one_le_refLen (r : Ref) : 1 ≤ refLen r := by simp [refLen]; omega

theorem refLen_prefixed_le {p : String} {K : ℕ} (hK : 1 + p.length ≤ K) (r : Ref) :
    refLen (r.prefixed p) ≤ K * refLen r :=
  le_mul_of_le_add (one_le_refLen r) (by rw [refLen_prefixed]) hK

mutual
theorem nodeLen_prefixed_le' (p : String) (orc : String → String) (L : ℕ)
    (hL : ∀ o, (orc o).length ≤ o.length + L) :
    ∀ n : Node, nodeLen (n.prefixed p orc) ≤ (1 + p.length + L) * nodeLen n
  | .call op ps ins outs => by
    have hr := sum_map_le_mul (1 + p.length + L) (fun r => refLen (r.prefixed p)) refLen
      (ins ++ outs) (fun r _ => refLen_prefixed_le (by omega) r)
    simp only [Node.prefixed, nodeLen, ← List.map_append, List.map_map, Function.comp_def]
      at hr ⊢
    exact add_le_mul_add (self_le_mul (by omega)) hr
  | .seq ns => by
    have := nodeLenAll_prefixed_le' p orc L hL ns
    simp only [Node.prefixed, nodeLen]; exact add_le_mul_add (self_le_mul (by omega)) this
  | .parallel i n b => by
    have := nodeLen_prefixed_le' p orc L hL b
    simp only [Node.prefixed, nodeLen]; exact add_le_mul_add (self_le_mul (by omega)) this
  | .loop i n b => by
    have := nodeLen_prefixed_le' p orc L hL b
    simp only [Node.prefixed, nodeLen]; exact add_le_mul_add (self_le_mul (by omega)) this
  | .until i m s b => by
    have := nodeLen_prefixed_le' p orc L hL b
    have hs := refLen_prefixed_le (p := p) (K := 1 + p.length + L) (by omega) s
    simp only [Node.prefixed, nodeLen]
    exact add_le_mul_add (add_le_mul_add (self_le_mul (by omega)) hs) this
  | .copy d s c => by
    have := one_le_refLen d; have := one_le_refLen s
    simp only [Node.prefixed, nodeLen, refLen_prefixed]
    exact bump (d := p.length) (j := 2) (by omega) (by omega) (by omega)
  | .select d c a b => by
    have := one_le_refLen d; have := one_le_refLen c
    have := one_le_refLen a; have := one_le_refLen b
    simp only [Node.prefixed, nodeLen, refLen_prefixed]
    exact bump (d := p.length) (j := 4) (by omega) (by omega) (by omega)
  | .gather d b x => by
    have := one_le_refLen d; have := one_le_refLen x
    simp only [Node.prefixed, nodeLen, refLen_prefixed, String.length_append]
    exact bump (d := p.length) (j := 3) (by omega) (by omega) (by omega)
  | .oracle o ins outs => by
    have hr := sum_map_le_mul (1 + p.length + L)
      (fun rc : Ref × Size => refLen (rc.1.prefixed p) + sizeLen rc.2)
      (fun rc => refLen rc.1 + sizeLen rc.2) (ins ++ outs)
      (fun rc _ => le_mul_of_le_add (d := p.length) (by have := one_le_refLen rc.1; omega)
        (by rw [refLen_prefixed]; omega) (by omega))
    have ho := hL o
    simp only [Node.prefixed, nodeLen, ← List.map_append, List.map_map, Function.comp_def]
      at hr ⊢
    exact add_le_mul_add (bump (d := L) (j := 1) (by omega) (by omega) (by omega)) hr
  | .invoke s sz bufs => by
    have hr := sum_map_le_mul (1 + p.length + L) (fun b : String => 1 + (p ++ b).length)
      (fun b => 1 + b.length) bufs
      (fun b _ => le_mul_of_le_add (d := p.length) (by omega) (by simp [String.length_append]; omega)
        (by omega))
    simp only [Node.prefixed, nodeLen, List.map_map, Function.comp_def] at hr ⊢
    exact add_le_mul_add (self_le_mul (by omega)) hr
theorem nodeLenAll_prefixed_le' (p : String) (orc : String → String) (L : ℕ)
    (hL : ∀ o, (orc o).length ≤ o.length + L) :
    ∀ ns : List Node,
      nodeLenAll (Node.prefixedAll p orc ns) ≤ (1 + p.length + L) * nodeLenAll ns
  | [] => by simp [Node.prefixedAll, nodeLenAll]
  | n :: ns => by
    have h1 := nodeLen_prefixed_le' p orc L hL n
    have h2 := nodeLenAll_prefixed_le' p orc L hL ns
    simp only [Node.prefixedAll, nodeLenAll]; exact add_le_mul_add h1 h2
end

/-! ### Results -/

theorem descLen_eq (impl : Implementation) :
    descLen impl = sizesLen impl.sizes + buffersLen impl.buffers + subcircuitsLen impl.subcircuits +
      algorithmsLen impl.algorithms := by
  rfl

theorem nodeLen_le_algorithmsLen {as : List Algorithm} {a : Algorithm} (h : a ∈ as) :
    nodeLen a.body ≤ algorithmsLen as := by
  induction as with
  | nil => simp at h
  | cons b as ih =>
    simp only [algorithmsLen, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem buffersLen_prefixed_le (p : String) (bs : List Buffer) :
    buffersLen (bs.map (Buffer.prefixed p)) ≤ (1 + p.length) * buffersLen bs := by
  unfold buffersLen
  rw [List.map_map]
  exact sum_map_le_mul _ _ _ bs fun b _ => le_mul_of_le_add (d := p.length) (by omega)
    (by simp [Buffer.prefixed, String.length_append]; omega) le_rfl

theorem nodeLen_prefixed_le (p : String) (orc : String → String) (L : ℕ)
    (hL : ∀ o, (orc o).length ≤ o.length + L) (n : Node) :
    nodeLen (n.prefixed p orc) ≤ (1 + p.length + L) * nodeLen n := by
  exact nodeLen_prefixed_le' p orc L hL n

theorem algorithmsLen_prefixed_le (p : String) (orc : String → String) (L : ℕ)
    (hL : ∀ o, (orc o).length ≤ o.length + L) (as : List Algorithm) :
    algorithmsLen (as.map (Algorithm.prefixed p orc)) ≤ (1 + p.length + L) * algorithmsLen as := by
  unfold algorithmsLen
  rw [List.map_map]
  refine sum_map_le_mul _ _ _ as fun a _ => ?_
  have hb := nodeLen_prefixed_le' p orc L hL a.body
  have hl : ∀ l : List String, ((l.map (p ++ ·)).map (1 + ·.length)).sum ≤
      (1 + p.length + L) * (l.map (1 + ·.length)).sum := fun l => by
    rw [List.map_map]
    exact sum_map_le_mul _ _ _ l fun b _ => le_mul_of_le_add (d := p.length) (by omega)
      (by simp [String.length_append]; omega) (by omega)
  have hi := hl a.inputs
  have ho := hl a.outputs
  simp only [Function.comp_def, Algorithm.prefixed, List.map_append, List.sum_append] at hi ho ⊢
  exact add_le_mul_add (add_le_mul_add (self_le_mul (by omega)) hb) (add_le_mul_add hi ho)

theorem subcircuitsLen_prefixed_le (p : String) (orc : String → String) (L : ℕ)
    (hL : ∀ o, (orc o).length ≤ o.length + L) (gs : List Subcircuit) :
    subcircuitsLen (gs.map (Subcircuit.prefixed p orc)) ≤ (1 + p.length + L) * subcircuitsLen gs := by
  unfold subcircuitsLen
  rw [List.map_map]
  refine sum_map_le_mul _ _ _ gs fun g _ => ?_
  have hb := nodeLen_prefixed_le' p orc L hL g.body
  have hr := sum_map_le_mul (1 + p.length + L) (fun b : String => 1 + (p ++ b).length)
    (fun b => 1 + b.length) g.bufParams
    (fun b _ => le_mul_of_le_add (d := p.length) (by omega)
      (by simp [String.length_append]; omega) (by omega))
  simp only [Function.comp_def, Subcircuit.prefixed, List.map_append, List.sum_append,
    List.map_map] at hr ⊢
  exact add_le_mul_add (add_le_mul_add (self_le_mul (by omega)) hb)
    (add_le_mul_add (self_le_mul (by omega)) hr)

theorem descLen_prefixed_le (A : Implementation) (p : String) (orc : String → String) (L : ℕ)
    (hL : ∀ o, (orc o).length ≤ o.length + L) :
    descLen (A.prefixed p orc) ≤ (1 + p.length + L) * descLen A := by
  rw [descLen_eq, descLen_eq]
  have h1 := buffersLen_prefixed_le p A.buffers
  have h1' : (1 + p.length) * buffersLen A.buffers ≤ (1 + p.length + L) * buffersLen A.buffers :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 := subcircuitsLen_prefixed_le p orc L hL A.subcircuits
  have h3 := algorithmsLen_prefixed_le p orc L hL A.algorithms
  simp only [Implementation.prefixed]
  exact add_le_mul_add (add_le_mul_add (add_le_mul_add (self_le_mul (by omega))
    (h1.trans h1')) h2) h3

theorem ops_prefixed (p : String) (orc : String → String) (n : Node) :
    (n.prefixed p orc).ops = n.ops := by
  exact ops_prefixed' p orc n

/-- Renaming keeps the exact work, when the host has the named sizes of `A`. -/
theorem exactWork_prefixed {R A : Implementation} {p : String} (orc : String → String)
    (hR : HostsBuffers R A p) (hs : R.sizes = A.sizes) (κ : ℕ) (n : Node) (env : String → ℕ) :
    exactWork R κ (n.prefixed p orc) env = exactWork A κ n env := by
  exact exactWork_prefixed' orc hR hs κ n env

/-- Renaming moves the charges with the oracle names. -/
theorem charges_prefixed {R A : Implementation} {p : String} (orc : String → String)
    (hR : HostsBuffers R A p) (κ : ℕ) (ch : String → ℕ → ℕ) (n : Node) (env : String → ℕ) :
    charges R κ ch (n.prefixed p orc) env = charges A κ (fun o => ch (orc o)) n env := by
  exact charges_prefixed' orc hR κ ch n env

end SigabaNeo.Program
