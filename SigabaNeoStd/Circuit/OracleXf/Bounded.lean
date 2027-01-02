import SigabaNeoStd.Circuit.OracleXf.Sim

/-!
# Simulations with a bound on state growth

For any state type `St`, the host store contains the encoded simulation state
followed by the adversary's renamed store. `Sim G μ Q enc enc' y x b` relates
the output laws of the host computation `y` and adversary computation `x`
when the initial state satisfies `G` and `μ st + b ≤ Q`. Each reachable state
still satisfies `G` and its measure increases by at most `b`.

`sim_node` proves this for every node of the expanded body given a simulation
of the replacement for each oracle call.
-/

set_option linter.unusedSectionVars false

namespace SigabaNeo.Circuit.OracleXf.Bounded

open SigabaNeo.Circuit Cslib

variable {St : Type}

/-! ### Simulations -/

section SimDef

variable (G : St → Prop) (μ : St → ℕ) (Q : ℕ)

/-- The reduction's computation `y` simulates the adversary's `x` through the encodings `enc`
(of the inputs) and `enc'` (of the results), with state growth bounded by `b`. -/
def Sim {α β α' β' : Type} (enc : St → α → β) (enc' : St → α' → β')
    (y : β → NB β') (x : α → NA St α') (b : ℕ) : Prop :=
  ∀ s st, G st → μ st + b ≤ Q →
    (y (enc st s)).run = ((x s).run.run st).map (fun q => q.1.map (enc' q.2)) ∧
    ∀ q ∈ ((x s).run.run st).support, G q.2 ∧ μ q.2 ≤ μ st + b

variable {G μ Q}

theorem Sim.mono {α β α' β' : Type} {enc : St → α → β} {enc' : St → α' → β'}
    {y : β → NB β'} {x : α → NA St α'} {b b' : ℕ} (h : Sim G μ Q enc enc' y x b) (hb : b ≤ b') :
    Sim G μ Q enc enc' y x b' := by
  intro s st hG hμ
  obtain ⟨h1, h2⟩ := h s st hG (by omega)
  exact ⟨h1, fun q hq => ⟨(h2 q hq).1, by have := (h2 q hq).2; omega⟩⟩

theorem Sim.bind {α β α' β' α'' β'' : Type} {enc : St → α → β} {enc' : St → α' → β'}
    {enc'' : St → α'' → β''} {y1 : β → NB β'} {x1 : α → NA St α'} {y2 : β' → NB β''}
    {x2 : α' → NA St α''} {b1 b2 : ℕ} (h1 : Sim G μ Q enc enc' y1 x1 b1)
    (h2 : Sim G μ Q enc' enc'' y2 x2 b2) :
    Sim G μ Q enc enc'' (fun s => y1 s >>= y2) (fun s => x1 s >>= x2) (b1 + b2) := by
  intro s st hG hμ
  obtain ⟨e1, s1⟩ := h1 s st hG (by omega)
  refine ⟨?_, ?_⟩
  · rw [runB_bind, e1, runA_bind, PMF.bind_map, PMF.map_bind]
    apply pmf_bind_congr
    rintro ⟨o, st'⟩ hq
    obtain ⟨hG', hμ'⟩ := s1 _ hq
    dsimp only at hG' hμ'
    cases o with
    | none => simp
    | some a =>
      simp only [Function.comp, Option.map_some]
      exact (h2 a st' hG' (by omega)).1
  · intro q hq
    rw [runA_bind, PMF.mem_support_bind_iff] at hq
    obtain ⟨⟨o, st'⟩, hq1, hq2⟩ := hq
    obtain ⟨hG', hμ'⟩ := s1 _ hq1
    dsimp only at hG' hμ' hq2
    cases o with
    | none =>
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hq2
      subst hq2; exact ⟨hG', by dsimp only; omega⟩
    | some a =>
      obtain ⟨hG'', hμ''⟩ := (h2 a st' hG' (by omega)).2 q hq2
      exact ⟨hG'', by omega⟩

theorem Sim.pure {α β : Type} {enc : St → α → β} :
    Sim G μ Q enc enc (fun s => (pure s : NB β)) (fun s => (pure s : NA St α)) 0 := by
  intro s st hG _
  refine ⟨by simp, fun q hq => ?_⟩
  simp only [runA_pure, PMF.support_pure, Set.mem_singleton_iff] at hq
  subst hq; exact ⟨hG, by dsimp only; omega⟩

theorem Sim.failure {α β α' β' : Type} {enc : St → α → β} {enc' : St → α' → β'} :
    Sim G μ Q enc enc' (fun _ => (failure : NB β')) (fun _ => (failure : NA St α')) 0 := by
  intro s st hG _
  refine ⟨by simp, fun q hq => ?_⟩
  simp only [runA_failure, PMF.support_pure, Set.mem_singleton_iff] at hq
  subst hq; exact ⟨hG, by dsimp only; omega⟩

/-- A computation of the adversary that does not touch the state. -/
theorem Sim.ofLift {α β α' β' : Type} {enc : St → α → β} {enc' : St → α' → β'}
    {y : β → NB β'} {x : α → NB α'}
    (h : ∀ s st, G st → (y (enc st s)).run = (x s).run.map (Option.map (enc' st))) :
    Sim G μ Q enc enc' y (fun s => liftB (x s)) 0 := by
  intro s st hG _
  refine ⟨by rw [h s st hG, run_liftB, PMF.map_comp]; rfl, fun q hq => ?_⟩
  rw [run_liftB, PMF.support_map] at hq
  obtain ⟨o, _, rfl⟩ := hq
  exact ⟨hG, by dsimp only; omega⟩

theorem Sim.foldlM {α β γ : Type} {enc : St → α → β} (fy : β → γ → NB β)
    (fx : α → γ → NA St α) (b : γ → ℕ) :
    ∀ l : List γ, (∀ a ∈ l, Sim G μ Q enc enc (fun s => fy s a) (fun s => fx s a) (b a)) →
      Sim G μ Q enc enc (fun s => l.foldlM fy s) (fun s => l.foldlM fx s) (l.map b).sum
  | [], _ => by simpa using (Sim.pure (G := G) (μ := μ) (Q := Q) (enc := enc))
  | a :: l, h => by
    have ih := Sim.foldlM fy fx b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    have := Sim.bind (h a List.mem_cons_self) ih
    simpa only [List.foldlM_cons, List.map_cons, List.sum_cons] using this

/-- Returning values that correspond under the encodings. -/
theorem Sim.pureMap {α β α' β' : Type} {enc : St → α → β} {enc' : St → α' → β'}
    (f : α → α') (g : β → β') (hfg : ∀ st s, g (enc st s) = enc' st (f s)) :
    Sim G μ Q enc enc' (fun s => (Pure.pure (g s) : NB β')) (fun s => (Pure.pure (f s) : NA St α')) 0 := by
  intro s st hG _
  refine ⟨by simp [hfg], fun q hq => ?_⟩
  simp only [runA_pure, PMF.support_pure, Set.mem_singleton_iff] at hq
  subst hq; exact ⟨hG, by dsimp only; omega⟩

/-- A computation on a store and a flag, simulated for each value of the flag. -/
theorem Sim.bool {α β α' β' : Type} {enc : St → α → β} {enc' : St → α' → β'}
    {y : β × Bool → NB β'} {x : α × Bool → NA St α'} {b : ℕ}
    (ht : Sim G μ Q enc enc' (fun s => y (s, true)) (fun s => x (s, true)) b)
    (hf : Sim G μ Q enc enc' (fun s => y (s, false)) (fun s => x (s, false)) b) :
    Sim G μ Q (fun st p => (enc st p.1, p.2)) enc' y x b := by
  rintro ⟨s, d⟩ st hG hμ
  cases d
  · exact hf s st hG hμ
  · exact ht s st hG hμ

end SimDef

/-! ### Nodes -/

theorem sum_map_le_add (l : List ℕ) (f g : ℕ → ℕ) :
    (l.map f).sum ≤ (l.map fun k => f k + g k).sum :=
  List.sum_le_sum fun _ _ => Nat.le_add_right _ _

section NodeSim

variable (A B : Implementation) (κA : ℕ)
  (R : String → List (Ref × Size × Size) → List (Ref × Size × Size) → Node)
  (E : St → Store) (HA : Handler (NA St)) (HB : Handler NB)
  (G : St → Prop) (μ : St → ℕ) (Q L : ℕ)

/-- The replaced oracle nodes simulate the adversary's oracle nodes. -/
def OracleSim : Prop :=
  ∀ o ins outs env, Program.exactWork A κA (.oracle o ins outs) env ≤ L →
    Sim G μ Q (encS E) (encS E) (fun s => Node.run B κA HB (top A R (.oracle o ins outs)) env s)
      (fun s => Node.run A κA HA (.oracle o ins outs) env s)
      (Program.exactWork A κA (.oracle o ins outs) env)

variable {A B κA R E HA HB G μ Q L}

theorem sim_lift (hE : ∀ st, ∀ e ∈ E st, Fresh ap e.1) (hosts : HostsBuffers B A ap)
    (n : Node) (env : String → ℕ)
    (hn : top A R n = n.prefixed ap id)
    (hrun : ∀ s, Node.run A κA HA n env s = Node.run A κA (HB.hom ψ) n env s) :
    Sim G μ Q (encS E) (encS E) (fun s => Node.run B κA HB (top A R n) env s)
      (fun s => Node.run A κA HA n env s) 0 := by
  have e : (fun s => Node.run A κA HA n env s) = fun s => liftB (Node.run A κA HB n env s) := by
    funext s; rw [hrun]; exact (Node.run_hom ψ A κA HB n env s).symm
  rw [e]
  refine Sim.ofLift fun s st _ => ?_
  simp only [encS, hn]
  rw [Node.run_prefixed id hosts κA HB n env (E st) s (hE st), Handler.comap_id, runB_bind]
  rw [PMF.map]
  congr 1; funext o; cases o <;> rfl

variable (hE : ∀ st, ∀ e ∈ E st, Fresh ap e.1) (hosts : HostsBuffers B A ap)
  (hc : ∀ k, HA.coins k = liftB (HB.coins k)) (Hor : OracleSim A B κA R E HA HB G μ Q L)
include hE hosts hc Hor

/-- Reading a stop flag of the adversary, in the reduction's store. -/
theorem sim_read (env : String → ℕ) (stop : Ref) :
    Sim G μ Q (encS E) (fun st (p : Store × Bool) => (encS E st p.1, p.2))
      (fun s => (do let c ← readRef κA s env (stop.prefixed ap) 1
                    pure (s, decide (c.headD 0 ≠ 0)) : NB (Store × Bool)))
      (fun s => (do let c ← readRef κA s env stop 1
                    pure (s, decide (c.headD 0 ≠ 0)) : NA St (Store × Bool))) 0 := by
  have e : (fun s => (do let c ← readRef κA s env stop 1
                         pure (s, decide (c.headD 0 ≠ 0)) : NA St (Store × Bool))) =
      fun s => liftB (do let c ← readRef κA s env stop 1
                         pure (s, decide (c.headD 0 ≠ 0)) : NB (Store × Bool)) := by
    funext s
    show _ = ψ.f _
    rw [ψ.map_bind, ψ.map_readRef]
    simp only [ψ.map_pureM]
  rw [e]
  refine Sim.ofLift fun s st _ => ?_
  simp only [encS]
  rw [readRef_prefixed' (hE st), runB_bind, runB_bind, PMF.map_bind]
  congr 1; funext o; cases o <;> simp

theorem coins_hom : HA.coins = (HB.hom ψ).coins := funext hc

mutual
/-- Every node of the adversary's expanded body is simulated by its transformation. -/
theorem sim_node : ∀ (n : Node) (env : String → ℕ), Program.exactWork A κA n env ≤ L →
    Sim G μ Q (encS E) (encS E) (fun s => Node.run B κA HB (top A R n) env s)
      (fun s => Node.run A κA HA n env s) (Program.exactWork A κA n env)
  | .call op ps ins outs, env, _ =>
    (sim_lift hE hosts _ env rfl fun s =>
      run_call_coins A κA (coins_hom hE hosts hc Hor) op ps ins outs env s).mono (Nat.zero_le _)
  | .copy d src c, env, _ =>
    (sim_lift hE hosts _ env rfl fun s => by rw [Node.run, Node.run]).mono (Nat.zero_le _)
  | .select d c a b, env, _ =>
    (sim_lift hE hosts _ env rfl fun s => by rw [Node.run, Node.run]).mono (Nat.zero_le _)
  | .gather d buf x, env, _ =>
    (sim_lift hE hosts _ env rfl fun s => by rw [Node.run, Node.run]).mono (Nat.zero_le _)
  | .oracle o ins outs, env, h => Hor o ins outs env h
  | .invoke g sz bufs, env, _ => by
    have : Sim G μ Q (encS E) (encS E) (fun s => Node.run B κA HB (top A R (.invoke g sz bufs)) env s)
        (fun s => Node.run A κA HA (.invoke g sz bufs) env s) 0 := by
      simp only [top, Node.xf, Node.run]
      exact Sim.failure
    exact this.mono (Nat.zero_le _)
  | .seq ns, env, h => by
    rw [Program.exactWork] at h ⊢
    have := sim_nodes ns env h
    simp only [top, Node.xf, Node.run] at this ⊢
    exact this
  | .loop i n b, env, h => by
    rw [Program.exactWork] at h ⊢
    have := Sim.foldlM (G := G) (μ := μ) (Q := Q) (enc := encS E)
      (fun s k => Node.run B κA HB (top A R b) (bindVar env i k) s)
      (fun s k => Node.run A κA HA b (bindVar env i k) s)
      (fun k => Program.exactWork A κA b (bindVar env i k)) (List.range (n.eval κA env))
      (fun k hk => sim_node b (bindVar env i k) (le_trans (le_sum_map_add
        (fun k => Program.exactWork A κA b (bindVar env i k))
        (fun k => (roundGlue (Program.raw A) i n b).eval κA (bindVar env i k)) hk) h))
    simp only [top, Node.xf, Node.run] at this ⊢
    exact this.mono (sum_map_le_add _ _ _)
  | .parallel i n b, env, h => by
    rw [Program.exactWork] at h ⊢
    have := Sim.foldlM (G := G) (μ := μ) (Q := Q) (enc := encS E)
      (fun s k => Node.run B κA HB (top A R b) (bindVar env i k) s)
      (fun s k => Node.run A κA HA b (bindVar env i k) s)
      (fun k => Program.exactWork A κA b (bindVar env i k)) (List.range (n.eval κA env))
      (fun k hk => sim_node b (bindVar env i k) (le_trans (le_sum_map_add
        (fun k => Program.exactWork A κA b (bindVar env i k))
        (fun k => (roundGlue (Program.raw A) i n b).eval κA (bindVar env i k)) hk) h))
    simp only [top, Node.xf, Node.run] at this ⊢
    exact this.mono (sum_map_le_add _ _ _)
  | .until i mm stop b, env, h => by
    rw [Program.exactWork] at h ⊢
    have hf := Sim.foldlM (G := G) (μ := μ) (Q := Q)
      (enc := fun st (p : Store × Bool) => (encS E st p.1, p.2))
      (fun p k => if p.2 then pure (p.1, true) else do
        let s ← Node.run B κA HB (top A R b) (bindVar env i k) p.1
        let c ← readRef κA s (bindVar env i k) (stop.prefixed ap) 1
        return (s, decide (c.headD 0 ≠ 0)))
      (fun p k => if p.2 then pure (p.1, true) else do
        let s ← Node.run A κA HA b (bindVar env i k) p.1
        let c ← readRef κA s (bindVar env i k) stop 1
        return (s, decide (c.headD 0 ≠ 0)))
      (fun k => Program.exactWork A κA b (bindVar env i k)) (List.range (mm.eval κA env))
      (fun k hk => Sim.bool
        (by
          intro s st hG hμ
          simp only [ite_true]
          exact ((Sim.pureMap (G := G) (μ := μ) (Q := Q) (enc := encS E)
            (enc' := fun st (p : Store × Bool) => (encS E st p.1, p.2))
            (fun s => (s, true)) (fun s => (s, true)) fun _ _ => rfl).mono
            (Nat.zero_le _)) s st hG hμ)
        ((Sim.bind (sim_node b (bindVar env i k) (le_trans (le_sum_map_add
            (fun k => Program.exactWork A κA b (bindVar env i k))
            (fun k => (roundGlue (Program.raw A) i mm (.seq [b, .copy stop stop 1])).eval κA
              (bindVar env i k)) hk) h))
          (sim_read hE hosts hc Hor (bindVar env i k) stop)).mono (Nat.le_of_eq (Nat.add_zero _))))
    have hfin : Sim G μ Q (fun st (p : Store × Bool) => (encS E st p.1, p.2)) (encS E)
        (fun p => (pure p.1 : NB Store)) (fun p => (pure p.1 : NA St Store)) 0 :=
      fun p st hG hμ => Sim.pure (G := G) (μ := μ) (Q := Q) (enc := encS E) p.1 st hG hμ
    have := (Sim.bind hf hfin).mono (le_trans (Nat.le_of_eq (Nat.add_zero _))
      (sum_map_le_add _ _ (fun k => (roundGlue (Program.raw A) i mm (.seq [b, .copy stop stop 1])).eval κA
        (bindVar env i k))))
    have hinit := Sim.pureMap (G := G) (μ := μ) (Q := Q) (enc := encS E)
      (enc' := fun st (p : Store × Bool) => (encS E st p.1, p.2))
      (fun s => (s, false)) (fun s => (s, false)) fun _ _ => rfl
    have := Sim.bind hinit this
    simp only [pure_bind, Nat.zero_add] at this
    simp only [top, Node.xf, Node.run]
    exact this

theorem sim_nodes : ∀ (ns : List Node) (env : String → ℕ), Program.exactWorkAll A κA ns env ≤ L →
    Sim G μ Q (encS E) (encS E)
      (fun s => Node.runAll B κA HB (Node.xfAll A R (wexp A) (wexp A) ns) env s)
      (fun s => Node.runAll A κA HA ns env s) (Program.exactWorkAll A κA ns env)
  | [], env, _ => by
    simp only [Node.xfAll, Node.runAll, Program.exactWorkAll]
    exact Sim.pure
  | n :: ns, env, h => by
    rw [Program.exactWorkAll] at h ⊢
    have := Sim.bind (sim_node n env (by omega)) (sim_nodes ns env (by omega))
    simp only [Node.xfAll, Node.runAll]
    exact this
end

end NodeSim

end SigabaNeo.Circuit.OracleXf.Bounded
