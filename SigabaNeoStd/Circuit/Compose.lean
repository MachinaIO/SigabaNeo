import SigabaNeoStd.Circuit.RenameRun
import SigabaNeoStd.Circuit.RenameCost

/-!
# Composing circuit programs

A reduction runs an attacker `A : Program ops` inside its own circuit. This file builds such
composite programs and proves their meaning and their cost in terms of the parts.

**Embedding (`Implementation.sandwich`, `Program.sandwich`).** A `Glue` is the reduction's own
code: its buffers, the interface of the composite algorithm, and two nodes `pre` and `post`. The
composite circuit `A.sandwich g p orc alg` has

* the named sizes and the subcircuits of `A` (subcircuit bodies renamed),
* the buffers of the glue, then the buffers of `A` renamed with the prefix `p`,
* one algorithm `g.name`: `pre`, then the body of `A`'s algorithm `alg` renamed, then `post`.

The oracle names of `A` are moved by `orc`; `Program.sandwich` uses `chanName f`, which forwards
`A`'s channel `i` to the channel `f i` of the composite. The glue reaches `A`'s buffer `b` as
`p ++ b`, so `pre` writes `A`'s inputs and `post` reads its outputs. The glue writes its sizes with
`κ` (and, when it must, the named sizes of `A`): it declares no named size and no subcircuit. Its
side conditions are `Glue.Fits g p` (decidable): its buffer names do not start with `p`, and
`pre` and `post` have no `invoke` node.

* `Implementation.run_sandwich`: the composite runs `pre`, then `A`'s algorithm on `A`'s part of
  the store (`Glue.inner`) with the oracles moved back (`Handler.comap orc`), then `post` on the
  glue's part (`Glue.outer`) followed by `A`'s final store.
* `Program.cost_sandwich`: `cost ≤ (1 + p.length + L) * A.cost + g.overhead R κ`, where `L`
  bounds the growth of an oracle name under `chanName f` and `Glue.overhead` is the description
  of the glue, the composite input and the work of the glue.
* `Program.queryCost_sandwich`: the charges of the glue plus `A.queryCost (c ∘ f)`.
* `Program.deterministic_sandwich`.

**Renaming a whole program (`Program.prefixed`, `Program.mapChannels`).** `Program.runOracle_prefixed`:
the renamed program runs as `A` with the handler `handler.comap orc`
(`Program.handler_comap_chanName_oracle` computes it for `chanName f`;
`Program.handler_comap_chanName_id`: for `f = id` it is `handler`). `Program.runOracleWith` is
`runOracle` with a given handler.
`Program.cost_prefixed_le`, `Program.queryCost_prefixed`, `Program.deterministic_prefixed`.

There is no general replacement of an oracle node by circuit code: an oracle node exchanges words,
and converting the elements of one port shape into another needs a verified Component for the
conversion.
-/

namespace SigabaNeo.Circuit

/-- The reduction's own code around one embedded algorithm. -/
structure Glue where
  /-- The name of the composite algorithm (and of the composite circuit). -/
  name : String := "main"
  /-- The buffers of the glue; their sizes are written with `κ` (and named sizes of the embedded
  circuit, if needed). -/
  buffers : List Buffer
  /-- The input buffers of the composite algorithm. -/
  inputs : List String
  /-- The output buffers of the composite algorithm. -/
  outputs : List String
  /-- Run before the embedded algorithm; typically writes its inputs `p ++ b`. -/
  pre : Node := .seq []
  /-- Run after the embedded algorithm; typically reads its outputs `p ++ b`. -/
  post : Node := .seq []

namespace Glue

/-- The side conditions of a glue for the prefix `p`: its buffer names do not start with `p`, and
its code has no `invoke` node. -/
def Fits (g : Glue) (p : String) : Prop :=
  (∀ b ∈ g.buffers, Fresh p b.name) ∧ g.pre.hasInvoke = false ∧ g.post.hasInvoke = false

instance (g : Glue) (p : String) : Decidable (g.Fits p) := by
  unfold Fits; infer_instance

/-- The glue's part of a store of the composite, with the keys of the glue's buffers. -/
def outer (g : Glue) (s : Store) : Store :=
  Store.withVals (g.buffers.map fun b => (b.name, #[])) s

/-- The embedded circuit's part of a store of the composite, with the keys of `A`'s buffers. -/
def inner (g : Glue) (A : Implementation) (s : Store) : Store :=
  Store.withVals (A.buffers.map fun b => (b.name, #[])) (s.drop g.buffers.length)

end Glue

/-- The body of the algorithm `alg` of `A`, or an empty node. -/
def Implementation.algBody (A : Implementation) (alg : String) : Node :=
  ((A.algorithm? alg).map (·.body)).getD (.seq [])

/-- The composite circuit: the glue `g` around the algorithm `alg` of `A`, whose buffers are
renamed with `p` and whose oracle names are moved by `orc`. -/
def Implementation.sandwich (A : Implementation) (g : Glue) (p : String)
    (orc : String → String) (alg : String) : Implementation where
  name := g.name
  vocabulary := A.vocabulary
  sizes := A.sizes
  buffers := g.buffers ++ A.buffers.map (Buffer.prefixed p)
  subcircuits := A.subcircuits.map (Subcircuit.prefixed p orc)
  algorithms := [{ name := g.name, inputs := g.inputs, outputs := g.outputs,
                   body := .seq [g.pre, (A.algBody alg).prefixed p orc, g.post] }]
  assumptions := A.assumptions

/-- The cost of the glue alone, in the composite circuit `R` at `κ`: the description, input
preparation and exact work. -/
def Glue.overhead (g : Glue) (R : Implementation) (κ : ℕ) : ℕ :=
  3 + g.name.length + Program.buffersLen g.buffers +
    ((g.inputs ++ g.outputs).map (1 + ·.length)).sum +
    Program.nodeLen g.pre + Program.nodeLen g.post + Program.inputBits R κ g.inputs +
    Program.exactWork R κ g.pre (R.sizeEnv κ) + Program.exactWork R κ g.post (R.sizeEnv κ)

/-! ### Structure of the composite -/

section Structure

variable {A : Implementation} {g : Glue} {p : String} {orc : String → String} {alg : String}

theorem Implementation.algBody_of_algorithm? {a : Algorithm} (ha : A.algorithm? alg = some a) :
    A.algBody alg = a.body := by
  simp [Implementation.algBody, ha]

theorem Implementation.sandwich_sizes : (A.sandwich g p orc alg).sizes = A.sizes := rfl

theorem Implementation.sandwich_sizeEnv (κ : ℕ) :
    (A.sandwich g p orc alg).sizeEnv κ = A.sizeEnv κ := rfl

theorem Implementation.algorithm?_sandwich :
    (A.sandwich g p orc alg).algorithm? g.name =
      some { name := g.name, inputs := g.inputs, outputs := g.outputs,
             body := .seq [g.pre, (A.algBody alg).prefixed p orc, g.post] } := by
  simp [Implementation.algorithm?, Implementation.sandwich]

theorem Implementation.hostsBuffers_sandwich (hg : ∀ b ∈ g.buffers, Fresh p b.name) :
    HostsBuffers (A.sandwich g p orc alg) A p := by
  intro b
  have h1 : g.buffers.find? (fun x => x.name == p ++ b) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simpa using (hg x hx).ne_append b
  have h2 : (A.buffers.map (Buffer.prefixed p)).find? (fun x => x.name == p ++ b) =
      (A.buffers.find? (fun x => x.name == b)).map (Buffer.prefixed p) := by
    rw [List.find?_map]
    congr 1
    congr 1
    funext x
    simp [Buffer.prefixed, Function.comp, append_left_inj']
  simp only [Implementation.buffer?, Implementation.sandwich, List.find?_append, h1, h2,
    Option.none_or]

theorem Implementation.body_sandwich (hg : g.Fits p) {a : Algorithm}
    (ha : A.algorithm? alg = some a) :
    (A.sandwich g p orc alg).body
        { name := g.name, inputs := g.inputs, outputs := g.outputs,
          body := .seq [g.pre, (A.algBody alg).prefixed p orc, g.post] } =
      .seq [g.pre, (A.body a).prefixed p orc, g.post] := by
  simp only [Implementation.body, Node.expand_seq, List.map, Implementation.sandwich,
    Node.expand_of_hasInvoke hg.2.1, Node.expand_of_hasInvoke hg.2.2,
    Implementation.algBody_of_algorithm? ha, Node.expand_prefixed]

end Structure

/-! ### Meaning -/

section Run

variable {m : Type → Type} [Monad m] [LawfulMonad m] [Alternative m] [LawfulFailure m]

private theorem keys_foldl_put (l : List (String × Array ℕ)) (s : Store) :
    (l.foldl (fun s (bx : String × Array ℕ) => s.put bx.1 bx.2) s).map Prod.fst =
      s.map Prod.fst := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons]; rw [ih, Store.keys_put]

private theorem withVals_prefixed (p : String) (s t : Store) :
    Store.withVals (s.prefixed p) t = (Store.withVals s t).prefixed p := by
  induction s generalizing t with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨x, v⟩ := e
    cases t with
    | nil => simpa [Store.prefixed, Store.withVals] using ih []
    | cons f t => obtain ⟨y, w⟩ := f; simpa [Store.prefixed, Store.withVals] using ih t

private theorem initStore_withVals {A : Implementation} {g : Glue} {p : String}
    {orc : String → String} {alg : String} (κ : ℕ) (xs : List (Array ℕ)) (t : Store) :
    Store.withVals ((A.sandwich g p orc alg).initStore κ g.inputs xs) t =
      g.outer t ++ (g.inner A t).prefixed p := by
  have hk : ((A.sandwich g p orc alg).initStore κ g.inputs xs).map Prod.fst =
      ((g.buffers.map fun b => (b.name, (#[] : Array ℕ))) ++
        Store.prefixed p (A.buffers.map fun b => (b.name, (#[] : Array ℕ)))).map Prod.fst := by
    rw [Implementation.initStore, keys_foldl_put]
    simp only [Implementation.sandwich, Store.prefixed, Buffer.prefixed, List.map_append,
      List.map_map, Function.comp_def]
  rw [Store.withVals_congr hk, Store.withVals_append, withVals_prefixed]
  simp [Glue.outer, Glue.inner]

/-- The meaning of the composite: `pre`, then the embedded algorithm on its part of the store with
the oracles moved back, then `post`. -/
theorem Implementation.run_sandwich {A : Implementation} {g : Glue} {p : String}
    {orc : String → String} {alg : String} {a : Algorithm} (ha : A.algorithm? alg = some a)
    (hg : g.Fits p) (κ : ℕ) (H : Handler m) (xs : List (Array ℕ)) :
    (A.sandwich g p orc alg).run κ H g.name xs = (do
      guardM (xs.length = g.inputs.length)
      guardM ((A.sandwich g p orc alg).inputsFit κ g.inputs xs)
      let s₁ ← Node.run (A.sandwich g p orc alg) κ H g.pre (A.sizeEnv κ)
        ((A.sandwich g p orc alg).initStore κ g.inputs xs)
      let sA ← Node.run A κ (H.comap orc) (A.body a) (A.sizeEnv κ) (g.inner A s₁)
      let s₃ ← Node.run (A.sandwich g p orc alg) κ H g.post (A.sizeEnv κ)
        (g.outer s₁ ++ sA.prefixed p)
      g.outputs.mapM (Store.get s₃)) := by
  rw [Implementation.run_of_algorithm? _ _ _ Implementation.algorithm?_sandwich,
    Implementation.body_sandwich hg ha]
  simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil, Implementation.sandwich_sizeEnv]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
  conv_lhs => rw [Node.run_withVals _ _ _ g.pre]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind]
  refine congrArg _ (funext fun s₁ => ?_)
  have hW : ∀ e ∈ g.outer s₁, Fresh p e.1 := by
    intro e he
    have : e.1 ∈ (g.outer s₁).map Prod.fst := List.mem_map_of_mem he
    rw [Glue.outer, Store.keys_withVals] at this
    simp only [List.map_map, List.mem_map] at this
    obtain ⟨b, hb, hbe⟩ := this
    simpa [← hbe] using hg.1 b hb
  rw [initStore_withVals, Node.run_prefixed orc (Implementation.hostsBuffers_sandwich hg.1) κ H
    _ _ _ _ hW]
  simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind]

end Run

end SigabaNeo.Circuit

namespace SigabaNeo.Program

open Cslib Circuit

variable {ops ops' : ℕ}

/-! ### Channels -/

theorem toNat?_empty : "".toNat? = none := by
  rw [← String.toNat?_toSlice]
  apply String.Slice.toNat?_eq_none
  cases h : "".toSlice.isNat
  · rfl
  · have := (String.Slice.isNat_iff.mp h).1
    simp at this

/-- Moving the oracle names along `f` moves the charges along `f`. -/
theorem charge_chanName (f : Fin ops → Fin ops') (c : Fin ops' × List Bool → ℕ) (o : String)
    (n : ℕ) : charge c (chanName f o) n = charge (fun q => c (f q.1, q.2)) o n := by
  unfold chanName
  rcases h : o.toNat? with _ | i
  · simp [charge, h, toNat?_empty]
  · by_cases hi : i < ops
    · simp [charge, h, hi, toNat?_toString]
    · simp [charge, h, hi, toNat?_empty]

/-- The handler of a program with `ops'` channels, seen through `chanName f`: the channel `i < ops`
queries the channel `f i`. -/
theorem handler_comap_chanName_oracle (f : Fin ops → Fin ops') (o : String)
    (ins : List (List ℕ × ℕ)) (outs : List (ℕ × ℕ)) :
    ((handler (ops := ops')).comap (chanName f)).oracle o ins outs =
      match o.toNat? with
      | some i => if h : i < ops then do
          let a ← OptionT.lift (ProbOracleComp.query (spec := Spec ops') (f ⟨i, h⟩, wordOf ins))
          pure (wordIn outs a)
        else failure
      | none => failure := by
  simp only [Handler.comap_oracle, chanName]
  rcases h : o.toNat? with _ | i
  · simp [handler, toNat?_empty]
  · by_cases hi : i < ops
    · simp [handler, hi, toNat?_toString]
    · simp [handler, hi, toNat?_empty]

theorem handler_comap_chanName_id :
    (handler (ops := ops)).comap (chanName (id : Fin ops → Fin ops)) = handler := by
  have : ∀ o ins outs, ((handler (ops := ops)).comap (chanName (id : Fin ops → Fin ops))).oracle
      o ins outs =
      (handler (ops := ops)).oracle o ins outs := by
    intro o ins outs
    rw [handler_comap_chanName_oracle]
    rcases h : o.toNat? with _ | i
    · simp [handler, h]
    · by_cases hi : i < ops <;> simp [handler, h, hi]
  cases hH : (handler (ops := ops)) with
  | mk coins oracle =>
    simp only [Handler.comap, Handler.mk.injEq, true_and]
    have h2 := this
    rw [hH] at h2
    funext o ins outs
    exact h2 o ins outs

/-! ### Runs with a given handler -/

/-- `runOracle` with the handler `H` in place of `handler`. -/
noncomputable def runOracleWith (P : Program ops) (H : Handler (OptionT (ProbOracleComp (Spec ops'))))
    (x : List Bool) : ProbOracleComp (Spec ops') (List Bool) := do
  let some a := P.circuit.algorithm? P.alg | pure []
  let ins := wordIn (shapes P.circuit P.κ a.inputs) x
  let r ← (P.circuit.run P.κ H P.alg (ins.map List.toArray)).run
  match r with
  | some ys => pure (wordOf (ys.map Array.toList |>.zip ((shapes P.circuit P.κ a.outputs).map (·.2))))
  | none => pure []

theorem runOracle_eq_runOracleWith (P : Program ops) (x : List Bool) :
    P.runOracle x = P.runOracleWith handler x := rfl

private theorem algorithm?_prefixed' (A : Implementation) (p : String) (orc : String → String)
    (alg : String) :
    (A.prefixed p orc).algorithm? alg = (A.algorithm? alg).map (Algorithm.prefixed p orc) := by
  simp only [Implementation.algorithm?, Implementation.prefixed, List.find?_map]
  rfl

private theorem shapes_prefixed (A : Implementation) (p : String) (orc : String → String)
    (κ : ℕ) (bs : List String) :
    shapes (A.prefixed p orc) κ (bs.map (p ++ ·)) = shapes A κ bs := by
  have hR := Implementation.hostsBuffers_prefixed A p orc
  simp only [shapes, List.map_map, Function.comp_def]
  congr 1
  funext b
  rw [lengthOf_prefixed (R := raw (A.prefixed p orc)) (A := raw A) hR rfl,
    widthOf_prefixed (R := raw (A.prefixed p orc)) (A := raw A) hR rfl]
  rfl

/-- A renamed program runs as the original, with the oracles moved by `orc`. -/
theorem runOracle_prefixed (P : Program ops) (p : String) (orc : String → String)
    (x : List Bool) :
    (P.prefixed p orc : Program ops').runOracle x = P.runOracleWith (handler.comap orc) x := by
  simp only [runOracle, runOracleWith, prefixed, algorithm?_prefixed']
  rcases h : P.circuit.algorithm? P.alg with _ | a
  · rfl
  · simp only [Option.map_some, Algorithm.prefixed, shapes_prefixed,
      Implementation.run_prefixed]
    rfl

/-- Moving the channels: the channel `i` of `P` is the channel `f i` of `P.mapChannels f`. -/
theorem runOracle_mapChannels (P : Program ops) (f : Fin ops → Fin ops') (x : List Bool) :
    (P.mapChannels f).runOracle x = P.runOracleWith (handler.comap (chanName f)) x :=
  runOracle_prefixed P "" (chanName f) x

theorem runOracle_mapChannels_id (P : Program ops) (x : List Bool) :
    (P.mapChannels (id : Fin ops → Fin ops)).runOracle x = P.runOracle x := by
  rw [runOracle_mapChannels, handler_comap_chanName_id]; rfl

/-! ### Costs of a renamed program -/

private theorem body_prefixed (A : Implementation) (p : String) (orc : String → String)
    (a : Algorithm) :
    (A.prefixed p orc).body (a.prefixed p orc) = (A.body a).prefixed p orc := by
  simp only [Implementation.body, Implementation.prefixed, Algorithm.prefixed]
  exact Node.expand_prefixed p orc A.subcircuits a.body

/-- Renaming grows the cost by at most the factor `1 + p.length + L`. -/
theorem cost_prefixed_le (P : Program ops) (p : String) (orc : String → String) (L : ℕ)
    (hL : ∀ o, (orc o).length ≤ o.length + L) :
    (P.prefixed p orc : Program ops').cost ≤ (1 + p.length + L) * P.cost := by
  have hd := descLen_prefixed_le P.circuit p orc L hL
  have hK : 1 ≤ 1 + p.length + L := by omega
  unfold cost
  simp only [prefixed, algorithm?_prefixed']
  rcases P.circuit.algorithm? P.alg with _ | a
  · simp only [Option.map_none, Nat.add_zero]
    calc 1 + descLen (P.circuit.prefixed p orc) ≤ (1 + p.length + L) * descLen P.circuit + 1 := by
          omega
      _ ≤ (1 + p.length + L) * descLen P.circuit + (1 + p.length + L) * 1 := by omega
      _ = (1 + p.length + L) * (1 + descLen P.circuit) := by ring
  · simp only [Option.map_some, body_prefixed]
    have hi : inputBits (P.circuit.prefixed p orc) P.κ (a.prefixed p orc).inputs =
        inputBits P.circuit P.κ a.inputs := by
      simp only [inputBits, Algorithm.prefixed, shapes_prefixed]
    rw [hi, exactWork_prefixed orc (Implementation.hostsBuffers_prefixed _ p orc) rfl]
    set E := inputBits P.circuit P.κ a.inputs +
      exactWork P.circuit P.κ (P.circuit.body a) (P.circuit.sizeEnv P.κ)
    have h1 : 1 + E ≤ (1 + p.length + L) * (1 + E) := Nat.le_mul_of_pos_left _ hK
    calc 1 + descLen (P.circuit.prefixed p orc) + E
          ≤ (1 + p.length + L) * descLen P.circuit + (1 + p.length + L) * (1 + E) := by omega
      _ = (1 + p.length + L) * (1 + descLen P.circuit + E) := by ring

theorem cost_mapChannels_le (P : Program ops) (f : Fin ops → Fin ops') (L : ℕ)
    (hL : ∀ o, (chanName f o).length ≤ o.length + L) :
    (P.mapChannels f).cost ≤ (1 + L) * P.cost := by
  have := cost_prefixed_le (ops' := ops') P "" (chanName f) L hL
  simpa [mapChannels] using this

/-- Renaming moves the charges with the channels. -/
theorem queryCost_prefixed (P : Program ops) (p : String) (f : Fin ops → Fin ops')
    (c : Fin ops' × List Bool → ℕ) :
    (P.prefixed p (chanName f) : Program ops').queryCost c =
      P.queryCost fun q => c (f q.1, q.2) := by
  unfold queryCost
  simp only [prefixed, algorithm?_prefixed']
  rcases P.circuit.algorithm? P.alg with _ | a
  · rfl
  · simp only [Option.map_some, body_prefixed]
    rw [charges_prefixed _ (Implementation.hostsBuffers_prefixed _ p _)]
    congr 1
    funext o n
    exact charge_chanName f c o n

theorem queryCost_mapChannels (P : Program ops) (f : Fin ops → Fin ops')
    (c : Fin ops' × List Bool → ℕ) :
    (P.mapChannels f).queryCost c = P.queryCost fun q => c (f q.1, q.2) :=
  queryCost_prefixed P "" f c

theorem deterministic_prefixed (P : Program ops) (p : String) (orc : String → String) :
    (P.prefixed p orc : Program ops').Deterministic ↔ P.Deterministic := by
  unfold Deterministic
  simp only [prefixed, algorithm?_prefixed']
  rcases P.circuit.algorithm? P.alg with _ | a
  · rfl
  · simp only [Option.map_some, body_prefixed, ops_prefixed]

theorem deterministic_mapChannels (P : Program ops) (f : Fin ops → Fin ops') :
    (P.mapChannels f).Deterministic ↔ P.Deterministic :=
  deterministic_prefixed P "" (chanName f)

/-! ### The composite program -/

/-- The composite program: the glue `g` around `A`, whose buffers are renamed with `p` and whose
channel `i` is forwarded to the channel `f i` of the composite. It runs at `A.κ`. -/
def sandwich (A : Program ops) (g : Glue) (p : String) (f : Fin ops → Fin ops') : Program ops' :=
  { circuit := A.circuit.sandwich g p (chanName f) A.alg, alg := g.name, κ := A.κ }

theorem sandwich_circuit (A : Program ops) (g : Glue) (p : String) (f : Fin ops → Fin ops') :
    (A.sandwich g p f).circuit = A.circuit.sandwich g p (chanName f) A.alg := rfl

private theorem buffersLen_append (bs bs' : List Buffer) :
    buffersLen (bs ++ bs') = buffersLen bs + buffersLen bs' := by
  simp [buffersLen]

/-- The cost of the composite: at most `1 + p.length + L` times the cost of `A`, plus the cost of
the glue alone. `L` bounds the growth of an oracle name under `chanName f`; the number of decimal
digits of `ops'` is always enough. -/
theorem cost_sandwich {A : Program ops} {g : Glue} {p : String} {f : Fin ops → Fin ops'}
    {a : Algorithm} (ha : A.circuit.algorithm? A.alg = some a) (hg : g.Fits p) (L : ℕ)
    (hL : ∀ o, (chanName f o).length ≤ o.length + L) :
    (A.sandwich g p f).cost ≤
      (1 + p.length + L) * A.cost + g.overhead (A.sandwich g p f).circuit A.κ := by
  have hR : HostsBuffers (A.circuit.sandwich g p (chanName f) A.alg) A.circuit p :=
    Implementation.hostsBuffers_sandwich hg.1
  have hmem : a ∈ A.circuit.algorithms := List.mem_of_find?_eq_some ha
  have hb := buffersLen_prefixed_le p A.circuit.buffers
  have hs := subcircuitsLen_prefixed_le p (chanName f) L hL A.circuit.subcircuits
  have hn := nodeLen_prefixed_le p (chanName f) L hL a.body
  have hna := nodeLen_le_algorithmsLen hmem
  have hK : 1 ≤ 1 + p.length + L := by omega
  rw [A.cost_eq ha, (A.sandwich g p f).cost_eq Implementation.algorithm?_sandwich]
  unfold Glue.overhead
  simp only [sandwich_circuit, sandwich]
  simp only [Implementation.body_sandwich hg ha, exactWork, exactWorkAll,
    exactWork_prefixed (chanName f) hR rfl, Implementation.sandwich_sizeEnv]
  rw [descLen_eq, descLen_eq]
  set Al := algorithmsLen A.circuit.algorithms with hAl
  simp only [Implementation.sandwich, buffersLen_append, algorithmsLen, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, nodeLen, nodeLenAll,
    Implementation.algBody_of_algorithm? ha]
  set K := 1 + p.length + L
  set S := sizesLen A.circuit.sizes
  set B := buffersLen A.circuit.buffers
  set G := subcircuitsLen A.circuit.subcircuits
  set E := exactWork A.circuit A.κ (A.circuit.body a) (A.circuit.sizeEnv A.κ)
  set I := inputBits A.circuit A.κ a.inputs
  have hexp : K * (1 + (S + B + G + Al) + (I + E)) =
      K * 1 + K * S + K * B + K * G + K * Al + K * I + K * E := by ring
  have h1 : 1 ≤ K * 1 := by omega
  have hS : S ≤ K * S := Nat.le_mul_of_pos_left _ hK
  have hE : E ≤ K * E := Nat.le_mul_of_pos_left _ hK
  have hB : (1 + p.length) * B ≤ K * B := Nat.mul_le_mul_right _ (by omega)
  have hnA : K * nodeLen a.body ≤ K * Al := Nat.mul_le_mul_left _ hna
  rw [hexp]
  omega

/-- The charges of the composite: those of the glue, and those of `A` with its channels moved
along `f`. -/
theorem queryCost_sandwich {A : Program ops} {g : Glue} {p : String} {f : Fin ops → Fin ops'}
    {a : Algorithm} (ha : A.circuit.algorithm? A.alg = some a) (hg : g.Fits p)
    (c : Fin ops' × List Bool → ℕ) :
    (A.sandwich g p f).queryCost c =
      charges (A.sandwich g p f).circuit A.κ (charge c) g.pre (A.circuit.sizeEnv A.κ) +
      A.queryCost (fun q => c (f q.1, q.2)) +
      charges (A.sandwich g p f).circuit A.κ (charge c) g.post (A.circuit.sizeEnv A.κ) := by
  have hR : HostsBuffers (A.circuit.sandwich g p (chanName f) A.alg) A.circuit p :=
    Implementation.hostsBuffers_sandwich hg.1
  unfold queryCost
  simp only [sandwich_circuit, sandwich]
  rw [Implementation.algorithm?_sandwich, ha]
  simp only [Implementation.body_sandwich hg ha, charges, chargesAll,
    charges_prefixed (chanName f) hR, Implementation.sandwich_sizeEnv]
  have : (fun o => charge c (chanName f o)) = charge (fun q => c (f q.1, q.2)) := by
    funext o n; exact charge_chanName f c o n
  rw [this]
  omega

/-- The composite is deterministic when the glue calls no randomized Component and `A` is
deterministic. -/
theorem deterministic_sandwich {A : Program ops} {g : Glue} {p : String} {f : Fin ops → Fin ops'}
    {a : Algorithm} (ha : A.circuit.algorithm? A.alg = some a) (hg : g.Fits p) :
    (A.sandwich g p f).Deterministic ↔
      (∀ o ∈ g.pre.ops ++ g.post.ops, o.component.rand = 0) ∧ A.Deterministic := by
  unfold Deterministic
  simp only [sandwich_circuit, sandwich]
  rw [Implementation.algorithm?_sandwich, ha]
  simp only [Implementation.body_sandwich hg ha, Option.map_some, Option.getD_some, Node.ops,
    Node.opsAll, ops_prefixed, List.append_nil, List.mem_append]
  constructor
  · intro h
    exact ⟨fun o ho => h o (by rcases ho with ho | ho <;> simp [ho]), fun o ho => h o (by simp [ho])⟩
  · rintro ⟨h1, h2⟩ o ho
    rcases ho with ho | ho | ho
    · exact h1 o (Or.inl ho)
    · exact h2 o ho
    · exact h1 o (Or.inr ho)

end SigabaNeo.Program
