import SigabaNeoStd.Machines.Graph.ExpLUTXf.Expand
import SigabaNeoStd.Examples.Regev.ReductionHom

/-!
# The host runs the transformed graph: the simulation of a node

A reduction hosts the graph `A` of an adversary: its graph `H` has its own buffers and `A`'s
buffers renamed with `ap` (`HostsBuffers H A ap`), and runs the transformation `top A R` of `A`'s
expanded body, every oracle node replaced by `R` (`SigabaNeoStd.Machines.Graph.ExpLUTXf.Basic`).
The run of `A` against a stateful oracle and the run of the host are taken in monads of laws:

* the adversary in `NA St = OptionT (StateT St PMF)`: failure, coins and the oracle's state;
* the host in `NB = OptionT PMF`: failure and coins.

The host's store is its own part `E st`, which encodes the oracle's state `st`, followed by the
adversary's store renamed with `ap` (`encS E st s`). `Sim G enc enc' y x` says that the host's
computation `y` has the law of the adversary's computation `x` read through the encodings, from
every state satisfying the invariant `G`, and that `G` holds on every reachable state.

`sim_node` proves it for every node of `A`'s expanded body whose exact work is at most `L`, from
the same fact for the replaced oracle nodes (`OracleSim`). `run_top` states the resulting equation
of laws, and `run_body` the one for the expanded body of an algorithm in a host whose subgraphs are
the transformed subgraphs of `A` (`expand_seq_top`).

This is the generic part of `SigabaNeoStd.Examples.Regev.ReductionSim`, for any replacement `R`
and any oracle state `St`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

namespace SigabaNeo.Graph.OracleXf

open SigabaNeo.Graph Cslib

/-- The monad of the adversary's run against a stateful oracle with states `St`. -/
abbrev NA (St : Type) := OptionT (StateT St PMF)

/-- The monad of the host's run. -/
abbrev NB := OptionT PMF

section Monads

variable {St : Type}

/-- A computation of the host, seen in the adversary's monad: the state is untouched. -/
noncomputable def liftB {α : Type} (y : NB α) : NA St α :=
  OptionT.mk fun st => y.run.map (·, st)

theorem run_liftB {α : Type} (y : NB α) (st : St) :
    (liftB y : NA St α).run.run st = y.run.map (·, st) := rfl

/-- `liftB` as a map of monads that can fail. -/
noncomputable def ψ : FailHom NB (NA St) where
  f := liftB
  map_pure a := by
    apply OptionT.ext; funext st
    show (PMF.pure (some a)).map (·, st) = PMF.pure (some a, st)
    simp
  map_bind x g := by
    apply OptionT.ext; funext st
    simp only [liftB, OptionT.run_bind, OptionT.run_mk]
    simp only [Option.elimM]
    show PMF.map _ (x.run >>= _) = (StateT.bind _ _) st
    simp only [StateT.bind]
    show PMF.map _ (x.run.bind _) = (PMF.map _ x.run).bind _
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext o
    cases o
    · show PMF.map _ (PMF.pure none) = PMF.pure (none, st)
      simp
    · rfl
  map_failure := by
    intro α
    apply OptionT.ext; funext st
    show (PMF.pure none).map (·, st) = PMF.pure (none, st)
    simp

theorem runB_bind {α β : Type} (x : NB α) (f : α → NB β) :
    (x >>= f).run = x.run.bind fun o => match o with
      | some a => (f a).run
      | none => PMF.pure none := by
  simp only [OptionT.run_bind, Option.elimM]
  show x.run.bind _ = _
  congr 1; funext o; cases o <;> rfl

theorem runA_bind {α β : Type} (x : NA St α) (f : α → NA St β) (st : St) :
    (x >>= f).run.run st = (x.run.run st).bind fun q => match q.1 with
      | some a => (f a).run.run q.2
      | none => PMF.pure (none, q.2) := by
  simp only [OptionT.run_bind, Option.elimM]
  show (x.run.run st).bind _ = _
  congr 1; funext q; obtain ⟨o, st'⟩ := q; cases o <;> rfl

theorem runB_pure {α : Type} (a : α) : (pure a : NB α).run = PMF.pure (some a) := rfl
theorem runA_pure {α : Type} (a : α) (st : St) :
    (pure a : NA St α).run.run st = PMF.pure (some a, st) := rfl
theorem runB_failure {α : Type} : (failure : NB α).run = PMF.pure none := rfl
theorem runA_failure {α : Type} (st : St) :
    (failure : NA St α).run.run st = PMF.pure (none, st) := rfl

theorem pmf_bind_congr {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext x
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

end Monads

/-! ### Simulations -/

section SimDef

variable {St : Type} (G : St → Prop)

/-- The host's computation `y` simulates the adversary's `x` through the encodings `enc` (of the
inputs) and `enc'` (of the results), from every state satisfying `G`: the laws agree, and every
reachable state satisfies `G`. -/
def Sim {α β α' β' : Type} (enc : St → α → β) (enc' : St → α' → β')
    (y : β → NB β') (x : α → NA St α') : Prop :=
  ∀ s st, G st →
    (y (enc st s)).run = ((x s).run.run st).map (fun q => q.1.map (enc' q.2)) ∧
    ∀ q ∈ ((x s).run.run st).support, G q.2

variable {G}

theorem Sim.bind {α β α' β' α'' β'' : Type} {enc : St → α → β} {enc' : St → α' → β'}
    {enc'' : St → α'' → β''} {y1 : β → NB β'} {x1 : α → NA St α'} {y2 : β' → NB β''}
    {x2 : α' → NA St α''} (h1 : Sim G enc enc' y1 x1) (h2 : Sim G enc' enc'' y2 x2) :
    Sim G enc enc'' (fun s => y1 s >>= y2) (fun s => x1 s >>= x2) := by
  intro s st hG
  obtain ⟨e1, s1⟩ := h1 s st hG
  refine ⟨?_, ?_⟩
  · rw [runB_bind, e1, runA_bind, PMF.bind_map, PMF.map_bind]
    apply pmf_bind_congr
    rintro ⟨o, st'⟩ hq
    have hG' := s1 _ hq
    dsimp only at hG'
    cases o with
    | none => simp
    | some a =>
      simp only [Function.comp, Option.map_some]
      exact (h2 a st' hG').1
  · intro q hq
    rw [runA_bind, PMF.mem_support_bind_iff] at hq
    obtain ⟨⟨o, st'⟩, hq1, hq2⟩ := hq
    have hG' := s1 _ hq1
    dsimp only at hG' hq2
    cases o with
    | none =>
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hq2
      subst hq2; exact hG'
    | some a => exact (h2 a st' hG').2 q hq2

theorem Sim.pure {α β : Type} {enc : St → α → β} :
    Sim G enc enc (fun s => (pure s : NB β)) (fun s => (pure s : NA St α)) := by
  intro s st hG
  refine ⟨by simp [runB_pure, runA_pure], fun q hq => ?_⟩
  simp only [runA_pure, PMF.support_pure, Set.mem_singleton_iff] at hq
  subst hq; exact hG

theorem Sim.failure {α β α' β' : Type} {enc : St → α → β} {enc' : St → α' → β'} :
    Sim G enc enc' (fun _ => (failure : NB β')) (fun _ => (failure : NA St α')) := by
  intro s st hG
  refine ⟨by simp [runB_failure, runA_failure], fun q hq => ?_⟩
  simp only [runA_failure, PMF.support_pure, Set.mem_singleton_iff] at hq
  subst hq; exact hG

/-- A computation of the adversary that does not touch the state. -/
theorem Sim.ofLift {α β α' β' : Type} {enc : St → α → β} {enc' : St → α' → β'}
    {y : β → NB β'} {x : α → NB α'}
    (h : ∀ s st, G st → (y (enc st s)).run = (x s).run.map (Option.map (enc' st))) :
    Sim G enc enc' y (fun s => liftB (x s)) := by
  intro s st hG
  refine ⟨by rw [h s st hG, run_liftB, PMF.map_comp]; rfl, fun q hq => ?_⟩
  rw [run_liftB, PMF.support_map] at hq
  obtain ⟨o, _, rfl⟩ := hq
  exact hG

theorem Sim.foldlM {α β γ : Type} {enc : St → α → β} (fy : β → γ → NB β)
    (fx : α → γ → NA St α) :
    ∀ l : List γ, (∀ a ∈ l, Sim G enc enc (fun s => fy s a) (fun s => fx s a)) →
      Sim G enc enc (fun s => l.foldlM fy s) (fun s => l.foldlM fx s)
  | [], _ => by simpa using (Sim.pure (G := G) (enc := enc))
  | a :: l, h => by
    have ih := Sim.foldlM fy fx l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    have := Sim.bind (h a List.mem_cons_self) ih
    simpa only [List.foldlM_cons] using this

/-- Returning values that correspond under the encodings. -/
theorem Sim.pureMap {α β α' β' : Type} {enc : St → α → β} {enc' : St → α' → β'}
    (f : α → α') (g : β → β') (hfg : ∀ st s, g (enc st s) = enc' st (f s)) :
    Sim G enc enc' (fun s => (Pure.pure (g s) : NB β')) (fun s => (Pure.pure (f s) : NA St α')) := by
  intro s st hG
  refine ⟨by simp [runB_pure, runA_pure, hfg], fun q hq => ?_⟩
  simp only [runA_pure, PMF.support_pure, Set.mem_singleton_iff] at hq
  subst hq; exact hG

/-- A computation on a store and a flag, simulated for each value of the flag. -/
theorem Sim.bool {α β α' β' : Type} {enc : St → α → β} {enc' : St → α' → β'}
    {y : β × Bool → NB β'} {x : α × Bool → NA St α'}
    (ht : Sim G enc enc' (fun s => y (s, true)) (fun s => x (s, true)))
    (hf : Sim G enc enc' (fun s => y (s, false)) (fun s => x (s, false))) :
    Sim G (fun st p => (enc st p.1, p.2)) enc' y x := by
  rintro ⟨s, d⟩ st hG
  cases d
  · exact hf s st hG
  · exact ht s st hG

end SimDef

/-! ### Nodes -/

theorem get_prefixed' {m : Type → Type} [Monad m] [Alternative m] {p : String} {sW : Store}
    (hW : ∀ e ∈ sW, Fresh p e.1) (sA : Store) (b : String) :
    (Store.get (sW ++ sA.prefixed p) (p ++ b) : m (Array ℕ)) = Store.get sA b := by
  simp only [Store.get, Store.lookup_append_prefixed hW]

theorem readRef_prefixed' {m : Type → Type} [Monad m] [Alternative m] {p : String} {sW : Store}
    (hW : ∀ e ∈ sW, Fresh p e.1) (κ : ℕ) (sA : Store) (env : String → ℕ) (r : Ref) (c : ℕ) :
    (readRef κ (sW ++ sA.prefixed p) env (r.prefixed p) c : m (List ℕ)) = readRef κ sA env r c := by
  unfold readRef
  simp only [Ref.prefixed]
  rw [get_prefixed' hW]
  rfl

/-- A call uses only the coins of the handler. -/
theorem run_call_coins {m : Type → Type} [Monad m] [Alternative m] (impl : Implementation)
    (κ : ℕ) {H H' : Handler m} (h : H.coins = H'.coins) (op : Op) (ps : List Size)
    (ins outs : List Ref) (env : String → ℕ) (s : Store) :
    Node.run impl κ H (.call op ps ins outs) env s = Node.run impl κ H' (.call op ps ins outs) env s := by
  obtain ⟨c, o⟩ := H; obtain ⟨c', o'⟩ := H'
  simp only at h; subst h
  rw [Node.run, Node.run]

theorem le_sum_map_add {k : ℕ} {l : List ℕ} (f g : ℕ → ℕ) (h : k ∈ l) :
    f k ≤ (l.map fun k => f k + g k).sum :=
  le_trans (Nat.le_add_right _ _) (List.le_sum_of_mem (List.mem_map_of_mem h))

/-- The host's store: its own part `E st`, then the adversary's store renamed with `ap`. -/
def encS {St : Type} (E : St → Store) (st : St) (s : Store) : Store := E st ++ s.prefixed ap

section NodeSim

variable {St : Type} (A H : Implementation) (kA : ℕ)
  (R : String → List (Ref × Size × Size) → List (Ref × Size × Size) → Node)
  (E : St → Store) (HA : Handler (NA St)) (HB : Handler NB) (G : St → Prop) (L : ℕ)

/-- **The hypothesis on the replacement**: at the top level of the host, the replacement of every
oracle node of `A` whose exact work is at most `L` (`top A R (.oracle o ins outs)`, which is
`R o` on the renamed regions with the widths `wexp A` of their buffers) simulates the oracle node
of `A`: from every encoded state satisfying `G`, the host's run has the law of the adversary's
run read through `encS E`, and every reachable state satisfies `G`. -/
def OracleSim : Prop :=
  ∀ o ins outs env, Program.exactWork A kA (.oracle o ins outs) env ≤ L →
    Sim G (encS E) (encS E) (fun s => Node.run H kA HB (top A R (.oracle o ins outs)) env s)
      (fun s => Node.run A kA HA (.oracle o ins outs) env s)

variable {A H kA R E HA HB G L}

theorem sim_lift (hE : ∀ st, ∀ e ∈ E st, Fresh ap e.1) (hosts : HostsBuffers H A ap)
    (n : Node) (env : String → ℕ) (hn : top A R n = n.prefixed ap id)
    (hrun : ∀ s, Node.run A kA HA n env s = Node.run A kA (HB.hom ψ) n env s) :
    Sim G (encS E) (encS E) (fun s => Node.run H kA HB (top A R n) env s)
      (fun s => Node.run A kA HA n env s) := by
  have e : (fun s => Node.run A kA HA n env s) = fun s => liftB (Node.run A kA HB n env s) := by
    funext s; rw [hrun]; exact (Node.run_hom ψ A kA HB n env s).symm
  rw [e]
  refine Sim.ofLift fun s st _ => ?_
  simp only [encS, hn]
  rw [Node.run_prefixed id hosts kA HB n env (E st) s (hE st), Handler.comap_id, runB_bind]
  rw [PMF.map]
  congr 1; funext o; cases o <;> rfl

variable (hE : ∀ st, ∀ e ∈ E st, Fresh ap e.1) (hosts : HostsBuffers H A ap)
  (hc : ∀ k, HA.coins k = liftB (HB.coins k)) (Hor : OracleSim A H kA R E HA HB G L)
include hE hosts hc Hor

/-- Reading a stop flag of the adversary, in the host's store. -/
theorem sim_read (env : String → ℕ) (stop : Ref) :
    Sim G (encS E) (fun st (p : Store × Bool) => (encS E st p.1, p.2))
      (fun s => (do let c ← readRef kA s env (stop.prefixed ap) 1
                    pure (s, decide (c.headD 0 ≠ 0)) : NB (Store × Bool)))
      (fun s => (do let c ← readRef kA s env stop 1
                    pure (s, decide (c.headD 0 ≠ 0)) : NA St (Store × Bool))) := by
  have e : (fun s => (do let c ← readRef kA s env stop 1
                         pure (s, decide (c.headD 0 ≠ 0)) : NA St (Store × Bool))) =
      fun s => liftB (do let c ← readRef kA s env stop 1
                         pure (s, decide (c.headD 0 ≠ 0)) : NB (Store × Bool)) := by
    funext s
    show _ = ψ.f _
    rw [ψ.map_bind, ψ.map_readRef]
    simp only [ψ.map_pureM]
  rw [e]
  refine Sim.ofLift fun s st _ => ?_
  simp only [encS]
  rw [readRef_prefixed' (hE st), runB_bind, runB_bind, PMF.map_bind]
  congr 1; funext o; cases o <;> simp [runB_pure]

theorem coins_hom : HA.coins = (HB.hom ψ).coins := funext hc

mutual
/-- **The simulation of a node**: every node of `A`'s expanded body whose exact work is at most
`L` is simulated by its transformation. -/
theorem sim_node : ∀ (n : Node) (env : String → ℕ), Program.exactWork A kA n env ≤ L →
    Sim G (encS E) (encS E) (fun s => Node.run H kA HB (top A R n) env s)
      (fun s => Node.run A kA HA n env s)
  | .call op ps ins outs, env, _ =>
    sim_lift hE hosts _ env rfl fun s =>
      run_call_coins A kA (coins_hom hE hosts hc Hor) op ps ins outs env s
  | .copy d src c, env, _ =>
    sim_lift hE hosts _ env rfl fun s => by rw [Node.run, Node.run]
  | .select d c a b, env, _ =>
    sim_lift hE hosts _ env rfl fun s => by rw [Node.run, Node.run]
  | .gather d buf x, env, _ =>
    sim_lift hE hosts _ env rfl fun s => by rw [Node.run, Node.run]
  | .oracle o ins outs, env, h => Hor o ins outs env h
  | .invoke g sz bufs, env, _ => by
    simp only [top, Node.xf, Node.run]
    exact Sim.failure
  | .seq ns, env, h => by
    rw [Program.exactWork] at h
    have := sim_nodes ns env h
    simp only [top, Node.xf, Node.run] at this ⊢
    exact this
  | .loop i n b, env, h => by
    rw [Program.exactWork] at h
    have := Sim.foldlM (G := G) (enc := encS E)
      (fun s k => Node.run H kA HB (top A R b) (bindVar env i k) s)
      (fun s k => Node.run A kA HA b (bindVar env i k) s) (List.range (n.eval kA env))
      (fun k hk => sim_node b (bindVar env i k) (le_trans (le_sum_map_add
        (fun k => Program.exactWork A kA b (bindVar env i k))
        (fun k => (roundGlue (Program.raw A) i n b).eval kA (bindVar env i k)) hk) h))
    simp only [top, Node.xf, Node.run] at this ⊢
    exact this
  | .parallel i n b, env, h => by
    rw [Program.exactWork] at h
    have := Sim.foldlM (G := G) (enc := encS E)
      (fun s k => Node.run H kA HB (top A R b) (bindVar env i k) s)
      (fun s k => Node.run A kA HA b (bindVar env i k) s) (List.range (n.eval kA env))
      (fun k hk => sim_node b (bindVar env i k) (le_trans (le_sum_map_add
        (fun k => Program.exactWork A kA b (bindVar env i k))
        (fun k => (roundGlue (Program.raw A) i n b).eval kA (bindVar env i k)) hk) h))
    simp only [top, Node.xf, Node.run] at this ⊢
    exact this
  | .until i mm stop b, env, h => by
    rw [Program.exactWork] at h
    have hf := Sim.foldlM (G := G)
      (enc := fun st (p : Store × Bool) => (encS E st p.1, p.2))
      (fun p k => if p.2 then pure (p.1, true) else do
        let s ← Node.run H kA HB (top A R b) (bindVar env i k) p.1
        let c ← readRef kA s (bindVar env i k) (stop.prefixed ap) 1
        return (s, decide (c.headD 0 ≠ 0)))
      (fun p k => if p.2 then pure (p.1, true) else do
        let s ← Node.run A kA HA b (bindVar env i k) p.1
        let c ← readRef kA s (bindVar env i k) stop 1
        return (s, decide (c.headD 0 ≠ 0)))
      (List.range (mm.eval kA env))
      (fun k hk => Sim.bool
        (by
          intro s st hG
          simp only [ite_true]
          exact (Sim.pureMap (G := G) (enc := encS E)
            (enc' := fun st (p : Store × Bool) => (encS E st p.1, p.2))
            (fun s => (s, true)) (fun s => (s, true)) fun _ _ => rfl) s st hG)
        (Sim.bind (sim_node b (bindVar env i k) (le_trans (le_sum_map_add
            (fun k => Program.exactWork A kA b (bindVar env i k))
            (fun k => (roundGlue (Program.raw A) i mm (.seq [b, .copy stop stop 1])).eval kA
              (bindVar env i k)) hk) h))
          (sim_read hE hosts hc Hor (bindVar env i k) stop)))
    have hfin : Sim G (fun st (p : Store × Bool) => (encS E st p.1, p.2)) (encS E)
        (fun p => (pure p.1 : NB Store)) (fun p => (pure p.1 : NA St Store)) :=
      fun p st hG => Sim.pure (G := G) (enc := encS E) p.1 st hG
    have := Sim.bind hf hfin
    have hinit := Sim.pureMap (G := G) (enc := encS E)
      (enc' := fun st (p : Store × Bool) => (encS E st p.1, p.2))
      (fun s => (s, false)) (fun s => (s, false)) fun _ _ => rfl
    have := Sim.bind hinit this
    simp only [pure_bind] at this
    simp only [top, Node.xf, Node.run]
    exact this

/-- `sim_node` on a list. -/
theorem sim_nodes : ∀ (ns : List Node) (env : String → ℕ), Program.exactWorkAll A kA ns env ≤ L →
    Sim G (encS E) (encS E)
      (fun s => Node.runAll H kA HB (Node.xfAll A R (wexp A) (wexp A) ns) env s)
      (fun s => Node.runAll A kA HA ns env s)
  | [], env, _ => by
    simp only [Node.xfAll, Node.runAll]
    exact Sim.pure
  | n :: ns, env, h => by
    rw [Program.exactWorkAll] at h
    have := Sim.bind (sim_node n env (by omega)) (sim_nodes ns env (by omega))
    simp only [Node.xfAll, Node.runAll]
    exact this
end

/-- **The simulation, as an equation of laws**: from an encoded state satisfying `G`, the
transformed node runs in the host as the node runs in `A` against the stateful oracle, read
through the encoding. -/
theorem run_top (n : Node) (env : String → ℕ) (hL : Program.exactWork A kA n env ≤ L) (st : St)
    (hG : G st) (s : Store) :
    (Node.run H kA HB (top A R n) env (encS E st s)).run =
      ((Node.run A kA HA n env s).run.run st).map fun q => q.1.map (encS E q.2) :=
  (sim_node hE hosts hc Hor n env hL s st hG).1

/-- Every state reachable by a node of work at most `L` satisfies `G`. -/
theorem good_top (n : Node) (env : String → ℕ) (hL : Program.exactWork A kA n env ≤ L) (st : St)
    (hG : G st) (s : Store) : ∀ q ∈ ((Node.run A kA HA n env s).run.run st).support, G q.2 :=
  (sim_node hE hosts hc Hor n env hL s st hG).2

end NodeSim

/-! ### Building the hypothesis, and the host's body -/

private theorem size_beq_const' (a : Size) (k : ℕ) (h : (a == Size.const k) = true) :
    a = .const k := by
  cases a with
  | const n =>
    have : (Size.const n == Size.const k) = (n == k) := rfl
    rw [this] at h; simp at h; rw [h]
  | _ => exact absurd h (by intro h; cases h)

private theorem eval_plus' (κ : ℕ) (env : String → ℕ) (a b : Size) :
    (Size.plus a b).eval κ env = a.eval κ env + b.eval κ env := by
  unfold Size.plus
  split
  · rename_i h; rw [size_beq_const' a 0 h]; simp [Size.eval]
  · split
    · rename_i _ h; rw [size_beq_const' b 0 h]; simp [Size.eval]
    · rfl

private theorem eval_times' (κ : ℕ) (env : String → ℕ) (a b : Size) :
    (Size.times a b).eval κ env = a.eval κ env * b.eval κ env := by
  unfold Size.times
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [size_beq_const' a 0 h]; simp [Size.eval]
    · rw [size_beq_const' b 0 h]; simp [Size.eval]
  · split
    · rename_i _ h; rw [size_beq_const' a 1 h]; simp [Size.eval]
    · split
      · rename_i _ _ h; rw [size_beq_const' b 1 h]; simp [Size.eval]
      · rfl

private theorem eval_foldl_plus' (κ : ℕ) (env : String → ℕ) :
    ∀ (l : List Size) (a : Size),
      (l.foldl Size.plus a).eval κ env = a.eval κ env + (l.map (·.eval κ env)).sum
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [eval_foldl_plus' κ env l, eval_plus']; omega

private theorem eval_sum' (κ : ℕ) (env : String → ℕ) (l : List Size) :
    (Size.sum l).eval κ env = (l.map (·.eval κ env)).sum := by
  simp [Size.sum, eval_foldl_plus', Size.eval]

/-- The width of a buffer as the glue reads it is the width a run reads. -/
theorem eval_widthOf_raw (A : Implementation) (κ : ℕ) (env : String → ℕ) (r : Ref) :
    ((Program.raw A).widthOf r.buf).eval κ env = widthAt A κ env r := by
  have : (Program.raw A).buffer? r.buf = A.buffer? r.buf := rfl
  simp only [Implementation.widthOf, widthAt, this]
  show (((A.buffer? r.buf).map Buffer.width).getD 0).eval κ env = _
  cases A.buffer? r.buf <;> rfl

/-- An oracle node pays the bits of each of its regions: a region of an oracle node of work at
most `L` has at most `L` bits. -/
theorem region_le_of_work {A : Implementation} {κ : ℕ} {o : String} {ins outs : List (Ref × Size)}
    {env : String → ℕ} {L : ℕ} (h : Program.exactWork A κ (.oracle o ins outs) env ≤ L) :
    ∀ rc ∈ ins ++ outs, rc.2.eval κ env * widthAt A κ env rc.1 ≤ L := by
  intro rc hrc
  have hle : rc.2.eval κ env * widthAt A κ env rc.1 ≤
      (((ins ++ outs).map fun (rc : Ref × Size) => Size.times ((Program.raw A).resolve rc.2)
        ((Program.raw A).widthOf rc.1.buf)).map (·.eval κ env)).sum := by
    rw [List.map_map]
    refine le_trans (le_of_eq ?_) (List.le_sum_of_mem (List.mem_map_of_mem (f := (fun (rc : Ref × Size) =>
      (Size.times ((Program.raw A).resolve rc.2) ((Program.raw A).widthOf rc.1.buf)).eval κ env)) hrc))
    rw [eval_times', eval_widthOf_raw]
    rfl
  have : Program.exactWork A κ (.oracle o ins outs) env =
      1 + (((ins ++ outs).map fun (rc : Ref × Size) => Size.times ((Program.raw A).resolve rc.2)
        ((Program.raw A).widthOf rc.1.buf)).map (·.eval κ env)).sum := by
    simp only [Program.exactWork, leafGlue, eval_sum']
  omega

section Build

variable {St : Type} {A H : Implementation} {kA : ℕ}
  {R : String → List (Ref × Size × Size) → List (Ref × Size × Size) → Node}
  {E : St → Store} {HA : Handler (NA St)} {HB : Handler NB} {G : St → Prop} {L : ℕ}

/-- **The hypothesis on the replacement, from an equation and an invariant**: it suffices that
on oracle nodes whose regions have at most `L` bits each, from an encoded state satisfying `G`,
the replacement has the law of the oracle node read through the encoding (`heq`), and `G` holds
on every reachable state (`hG`). -/
theorem oracleSim_of
    (heq : ∀ o ins outs env st s, G st →
      (∀ rc ∈ ins ++ outs, rc.2.eval kA env * widthAt A kA env rc.1 ≤ L) →
      (Node.run H kA HB (R o (ins.map fun (r, c) => (r.prefixed ap, c, wexp A r.buf))
          (outs.map fun (r, c) => (r.prefixed ap, c, wexp A r.buf))) env (encS E st s)).run =
        ((Node.run A kA HA (.oracle o ins outs) env s).run.run st).map
          fun q => q.1.map (encS E q.2))
    (hG : ∀ o ins outs env st s, G st →
      (∀ rc ∈ ins ++ outs, rc.2.eval kA env * widthAt A kA env rc.1 ≤ L) →
      ∀ q ∈ ((Node.run A kA HA (.oracle o ins outs) env s).run.run st).support, G q.2) :
    OracleSim A H kA R E HA HB G L := by
  intro o ins outs env hw s st hst
  exact ⟨heq o ins outs env st s hst (region_le_of_work hw),
    hG o ins outs env st s hst (region_le_of_work hw)⟩

end Build

/-- **The host's body**: in a host whose subgraphs are the transformed subgraphs of `A`, an
algorithm whose body is `pre ++ [top A R b] ++ post`, with host code `pre`, `post` without
`invoke`, has the expanded body `pre ++ [top A R (b.expand A.subgraphs)] ++ post`. With
`b = a.body` the middle node is `top A R (A.body a)`, to which `run_top` applies. -/
theorem body_host (A H : Implementation)
    (R : String → List (Ref × Size × Size) → List (Ref × Size × Size) → Node)
    (hR : RCommutes R) (hR2 : ∀ o ins outs subs, (R o ins outs).inline subs = R o ins outs)
    (hsub : H.subgraphs = A.subgraphs.map (subgraph A R)) (m : Algorithm) (pre post : List Node)
    (b : Node) (hm : m.body = .seq (pre ++ top A R b :: post))
    (hpre : ∀ n ∈ pre, n.hasInvoke = false) (hpost : ∀ n ∈ post, n.hasInvoke = false) :
    H.body m = .seq (pre ++ top A R (b.expand A.subgraphs) :: post) := by
  rw [Implementation.body, hm, hsub]
  exact expand_seq_top A R hR hR2 pre post hpre hpost b

end SigabaNeo.Graph.OracleXf
