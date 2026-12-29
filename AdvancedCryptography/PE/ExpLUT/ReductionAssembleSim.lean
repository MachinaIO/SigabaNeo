import PE.ExpLUT.ReductionAssembleClosed
import PE.ExpLUT.ReductionSetupInit
import PE.ExpLUT.ReductionSetupRun
import SigabaNeoStd.Circuit.OracleXf.SimInterp

/-!
# The assembly of the reduction: the pieces

* the reduction's circuit hosts the adversary's buffers (`hosts_rcircuit`) and its own part of the
  store is fresh for the adversary's prefix (`fresh_E`);
* the experiment's oracle `oracleR` keeps the states `Good` (`oracleR_good`), and so does an
  oracle node of the adversary (`pres_oracle`), which with `OracleGoal` gives the hypothesis
  `OracleSim` of the generic simulation (`oracleSim_red`);
* the selection check fails exactly when no attribute was selected (`run_selCheck`);
* the constants are wide enough (`consts_wide`), and the instance word fits the reduction's
  input buffers (`fit_redInputs`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Dim Arch
open AdvancedCryptography.PE AdvancedCryptography.PE.BranchingProgram

namespace Asm

/-! ### The handlers are the generic ones -/

theorem HA_eq {κ : ℕ} (O : Fin 3 × List Bool → StateT (St κ) PMF (List Bool)) :
    (HA O : Handler (Red.NA κ)) = HAof O := rfl

theorem HB_eq' : (HB : Handler Red.NB) = HBof := rfl

/-! ### The circuit -/

section Circuit

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

theorem fresh_E (inst : Bridge.CInst C.D) (il : ℕ) :
    ∀ st, ∀ e ∈ E C inst il st, Fresh ap e.1 := by
  intro st e he
  simp only [E, List.mem_map] at he
  obtain ⟨b, hb, rfl⟩ := he
  exact Stp.fresh_own C b hb

theorem hosts_rcircuit : HostsBuffers (rcircuit C A kA a) A ap := by
  intro b
  have h1 : (ownBuffers C).find? (fun x => x.name == ap ++ b) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simpa using (Stp.fresh_own C x hx).ne_append b
  have h2 : (A.buffers.map (Buffer.prefixed ap)).find? (fun x => x.name == ap ++ b) =
      (A.buffers.find? (fun x => x.name == b)).map (Buffer.prefixed ap) := by
    rw [List.find?_map]
    congr 1
    congr 1
    funext x
    simp [Buffer.prefixed, Function.comp, append_left_inj']
  simp only [Implementation.buffer?, rcircuit, List.find?_append, h1, h2, Option.none_or]

theorem algorithm?_rcircuit : (rcircuit C A kA a).algorithm? "main" = some (mainAlg C A kA a) := by
  simp [Implementation.algorithm?, rcircuit, mainAlg]

theorem sizeEnv_rcircuit : (rcircuit C A kA a).sizeEnv kA = A.sizeEnv kA := rfl

theorem shapes_rcircuit_prefixed (bs : List String) :
    Program.shapes (rcircuit C A kA a) kA (bs.map (ap ++ ·)) = Program.shapes A kA bs := by
  simp only [Program.shapes_eq, List.map_map, Function.comp_def, sizeEnv_rcircuit]
  congr 1
  funext b
  rw [hosts_rcircuit C A kA a b]
  cases A.buffer? b <;> rfl

end Circuit

/-! ### States kept good -/

section Pres

variable {St : Type} (G : St → Prop)

/-- The computation `x` of the adversary keeps the states satisfying `G`. -/
def Pres {α : Type} (x : OracleXf.NA St α) : Prop :=
  ∀ st, G st → ∀ q ∈ (x.run.run st).support, G q.2

variable {G}

theorem Pres.bind {α β : Type} {x : OracleXf.NA St α} {f : α → OracleXf.NA St β} (hx : Pres G x)
    (hf : ∀ a, Pres G (f a)) : Pres G (x >>= f) := by
  intro st hst q hq
  rw [runA_bind, PMF.mem_support_bind_iff] at hq
  obtain ⟨⟨o, st'⟩, h1, h2⟩ := hq
  have := hx st hst _ h1
  cases o with
  | none =>
    simp only [PMF.support_pure, Set.mem_singleton_iff] at h2
    subst h2; exact this
  | some a => exact hf a st' this q h2

theorem Pres.liftB {α : Type} (y : OracleXf.NB α) : Pres G (OracleXf.liftB y : OracleXf.NA St α) := by
  intro st hst q hq
  rw [run_liftB, PMF.support_map] at hq
  obtain ⟨o, -, rfl⟩ := hq
  exact hst

theorem Pres.pure {α : Type} (a : α) : Pres G (Pure.pure a : OracleXf.NA St α) := by
  intro st hst q hq
  rw [runA_pure] at hq
  simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
  subst hq; exact hst

theorem Pres.failure {α : Type} : Pres G (Alternative.failure : OracleXf.NA St α) := by
  intro st hst q hq
  rw [runA_failure] at hq
  simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
  subst hq; exact hst

theorem Pres.lift {α : Type} (p : StateT St PMF α)
    (hp : ∀ st, G st → ∀ q ∈ (p st).support, G q.2) : Pres G (OptionT.lift p) := by
  intro st hst q hq
  simp only [OptionT.run_lift] at hq
  change q ∈ ((p st).bind fun r => PMF.pure (some r.1, r.2)).support at hq
  rw [PMF.mem_support_bind_iff] at hq
  obtain ⟨r, h1, h2⟩ := hq
  simp only [PMF.support_pure, Set.mem_singleton_iff] at h2
  subst h2
  exact hp st hst r h1

theorem Pres.readRef (κ : ℕ) (s : Store) (env : String → ℕ) (r : Ref) (c : ℕ) :
    Pres G (SigabaNeo.Circuit.readRef κ s env r c : OracleXf.NA St (List ℕ)) := by
  rw [← (ψ (St := St)).map_readRef]; exact Pres.liftB _

theorem Pres.writeRef (impl : Implementation) (κ : ℕ) (s : Store) (env : String → ℕ) (r : Ref)
    (xs : List ℕ) :
    Pres G (SigabaNeo.Circuit.writeRef impl κ s env r xs : OracleXf.NA St Store) := by
  rw [← (ψ (St := St)).map_writeRef]; exact Pres.liftB _

theorem Pres.guardM (b : Bool) : Pres G (SigabaNeo.Circuit.guardM b : OracleXf.NA St Unit) := by
  rw [← (ψ (St := St)).map_guardM]; exact Pres.liftB _

theorem Pres.mapM {α β : Type} (f : α → OracleXf.NA St β) (hf : ∀ a, Pres G (f a)) :
    ∀ l : List α, Pres G (l.mapM f)
  | [] => by simpa using Pres.pure (G := G) ([] : List β)
  | a :: l => by
    rw [List.mapM_cons]
    exact Pres.bind (hf a) fun b => Pres.bind (Pres.mapM f hf l) fun bs => Pres.pure _

theorem Pres.foldlM {α β : Type} (f : β → α → OracleXf.NA St β) (hf : ∀ b a, Pres G (f b a)) :
    ∀ (l : List α) (b : β), Pres G (l.foldlM f b)
  | [], b => by simpa using Pres.pure (G := G) b
  | a :: l, b => by
    rw [List.foldlM_cons]
    exact Pres.bind (hf b a) fun b' => Pres.foldlM f hf l b'

/-- **An oracle node keeps the states** when the handler's oracle does. -/
theorem pres_oracle (A : Implementation) (kA : ℕ) (H : Handler (OracleXf.NA St))
    (hH : ∀ o xs shp, Pres G (H.oracle o xs shp)) (o : String) (ins outs : List (Ref × Size))
    (env : String → ℕ) (s : Store) : Pres G (Node.run A kA H (.oracle o ins outs) env s) := by
  rw [Node.run]
  refine Pres.bind (Pres.mapM _ (fun p => ?_) ins) fun xs => Pres.bind (Pres.guardM _) fun _ =>
    Pres.bind (hH _ _ _) fun ys => Pres.bind (Pres.guardM _) fun _ =>
      Pres.foldlM _ (fun s' p => ?_) _ _
  · exact Pres.bind (Pres.readRef _ _ _ _ _) fun _ => Pres.pure _
  · exact Pres.bind (Pres.guardM _) fun _ => Pres.writeRef _ _ _ _ _ _

theorem pres_HAof {n : ℕ} (O : Fin n × List Bool → StateT St PMF (List Bool))
    (hO : ∀ q st, G st → ∀ p ∈ (O q st).support, G p.2) (o : String) (xs : List (List ℕ × ℕ))
    (shp : List (ℕ × ℕ)) : Pres G ((HAof O).oracle o xs shp) := by
  simp only [HAof]
  split
  · split
    · exact Pres.bind (Pres.lift _ (hO _)) fun _ => Pres.pure _
    · exact Pres.failure
  · exact Pres.failure

end Pres

/-! ### The experiment's oracle keeps the states good -/

section Good

variable (S κ : ℕ) (hS : 0 < S)

theorem oracleR_good (keyW : MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool))
    (inst : Bridge.CInst (dims S κ)) (q : Fin 3 × List Bool) :
    ∀ st : St κ, (st.attr.isSome = st.sec.isSome ∧ ∀ σ, st.sec = some σ →
        st.attr = some σ.1 ∧ σ.2.length = selCoins S κ) →
      ∀ p ∈ (oracleR (specC S κ hS keyW inst) q st).support,
        p.2.attr.isSome = p.2.sec.isSome ∧ ∀ σ, p.2.sec = some σ →
          p.2.attr = some σ.1 ∧ σ.2.length = selCoins S κ := by
  intro st hst p hp
  unfold oracleR at hp
  split_ifs at hp
  · split at hp
    · rename_i x _ _
      rw [PMF.support_map] at hp
      obtain ⟨σ, hσ, rfl⟩ := hp
      change σ ∈ ((BitString.uniformList (selCoins S κ)).map fun cs => (x, cs)).support at hσ
      rw [PMF.support_map] at hσ
      obtain ⟨cs, hcs, rfl⟩ := hσ
      refine ⟨rfl, fun σ' hσ' => ?_⟩
      cases hσ'
      exact ⟨rfl, BitString.length_of_mem_support_uniformList hcs⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact hst
  · split at hp
    · split_ifs at hp
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
        subst hp; exact hst
      · simp only [PMF.support_map, Set.mem_image] at hp
        obtain ⟨_, -, rfl⟩ := hp; exact hst
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact hst
  · split at hp
    · simp only [PMF.support_map, Set.mem_image] at hp
      obtain ⟨_, -, rfl⟩ := hp; exact hst
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact hst

end Good

/-! ### The selection check -/

section SelCheck

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

theorem own_mem_t : cbuf "r.t" 1 1 ∈ ownBuffers C := by simp [ownBuffers]
theorem own_mem_t2 : cbuf "r.t2" 1 1 ∈ ownBuffers C := by simp [ownBuffers]

theorem len_t : Stp.ownLen C "r.t" = 1 := Stp.ownLen_mem C _ (own_mem_t C)
theorem len_t2 : Stp.ownLen C "r.t2" = 1 := Stp.ownLen_mem C _ (own_mem_t2 C)
theorem wid_t : Stp.ownWidth C "r.t" = 1 := by
  have h := Stp.find?_own C _ (own_mem_t C)
  simp only [cbuf] at h
  simp [Stp.ownWidth, h, Size.eval]
theorem wid_t2 : Stp.ownWidth C "r.t2" = 1 := by
  have h := Stp.find?_own C _ (own_mem_t2 C)
  simp only [cbuf] at h
  simp [Stp.ownWidth, h, Size.eval]

theorem mem_one1 : "r.one1" ∈ Stp.ownNames := by simp [Stp.ownNames]
theorem mem_sel : "r.sel" ∈ Stp.ownNames := by
  simp only [Stp.ownNames, List.mem_append]; left; decide
theorem mem_t : "r.t" ∈ Stp.ownNames := by simp [Stp.ownNames]
theorem mem_t2 : "r.t2" ∈ Stp.ownNames := by simp [Stp.ownNames]

/-- **The selection check**: with the selection bit `b` in `r.sel`, it fails when `b = 0` and
otherwise only writes the scratch buffers `r.t`, `r.t2`. -/
theorem run_selCheck (f : String → Array ℕ) (Z : Store) (env : String → ℕ) (b : ℕ) (hb : b ≤ 1)
    (h1 : f "r.one1" = #[1]) (hs : f "r.sel" = #[b]) (ht : (f "r.t").size = 1)
    (ht2 : (f "r.t2").size = 1) :
    (b = 1 → ∃ f', Node.run (rcircuit C A kA a) kA HB selCheck env (Stp.own C f Z) =
      pure (Stp.own C f' Z)) ∧
    (b = 0 → Node.run (rcircuit C A kA a) kA HB selCheck env (Stp.own C f Z) = failure) := by
  have r1 : (readRef kA (Stp.own C f Z) env (fr "r.one1") 1 : NB (List ℕ)) = pure [1] := by
    rw [Stp.readRef_fr (C := C) (kA := kA) (f := f) (Z := Z) (env := env) "r.one1" (mem_one1)
      1 (by simp [h1])]
    simp [h1]
  have r2 : (readRef kA (Stp.own C f Z) env (fr "r.sel") 1 : NB (List ℕ)) = pure [b] := by
    rw [Stp.readRef_fr (C := C) (kA := kA) (f := f) (Z := Z) (env := env) "r.sel" (mem_sel)
      1 (by simp [hs])]
    simp [hs]
  set t := ((1 != 0 && !(b != 0)) : Bool).toNat with htdef
  have hcall := Stp.run_call_own C A kA a oAndNot [] [fr "r.one1", fr "r.sel"] [fr "r.t"]
    [[1], [b]] f Z env ⟨rfl, rfl⟩
    (by
      simp only [oAndNot, SigabaNeo.Circuit.Ops.AndNot, SigabaNeo.Circuit.Ops.pt,
        List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Size.eval]
      rw [r1, r2]; simp only [pure_bind])
    (by
      simp only [oAndNot, SigabaNeo.Circuit.Ops.AndNot, SigabaNeo.Circuit.Ops.pt,
        List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Size.eval]
      simp; omega) rfl rfl rfl
    (by
      intro p hp
      simp only [oAndNot, SigabaNeo.Circuit.Ops.AndNot, List.zip_cons_cons, List.zip_nil_right,
        List.mem_singleton] at hp
      subst hp
      dsimp only [fr]
      refine ⟨mem_t, rfl, by rw [len_t]; rfl, ?_⟩
      intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      rw [wid_t]
      simpa using Bool.toNat_lt _)
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; dsimp only [fr]; rw [len_t]; exact ht)
  have hcall' : Node.run (rcircuit C A kA a) kA HB (.call oAndNot [] [fr "r.one1", fr "r.sel"] [fr "r.t"])
      env (Stp.own C f Z) = pure (Stp.own C (Stp.writes f [(fr "r.t", [t])]) Z) := hcall
  rw [show selCheck = Node.seq [.call oAndNot [] [fr "r.one1", fr "r.sel"] [fr "r.t"],
    .gather (fr "r.t2") "r.one1" (fr "r.t")] from rfl, Node.run]
  simp only [Node.runAll, hcall', pure_bind]
  set f1 := Stp.writes f [(fr "r.t", [t])] with hf1
  have hf1t : f1 "r.t" = #[t] := by
    simp [hf1, Stp.writes, oAndNot, SigabaNeo.Circuit.Ops.AndNot, fr, SigabaNeo.Circuit.Ops.elem, htdef]
  have hf1one : f1 "r.one1" = #[1] := by
    simp [hf1, Stp.writes, oAndNot, SigabaNeo.Circuit.Ops.AndNot, fr, h1]
  have hf1t2 : (f1 "r.t2").size = 1 := by
    simp [hf1, Stp.writes, oAndNot, SigabaNeo.Circuit.Ops.AndNot, fr, ht2]
  have r3 : (readRef kA (Stp.own C f1 Z) env (fr "r.t") 1 : NB (List ℕ)) = pure [t] := by
    rw [Stp.readRef_fr (C := C) (kA := kA) (f := f1) (Z := Z) (env := env) "r.t" mem_t 1
      (by simp [hf1t])]
    simp [hf1t]
  have hget : (Store.get (Stp.own C f1 Z) "r.one1" : NB (Array ℕ)) = pure #[1] := by
    simp [Store.get, Stp.lookup_own C f1 Z _ mem_one1, hf1one]
  rw [Node.run]
  simp only [r3, hget, pure_bind, List.headD_cons]
  constructor
  · intro hb1
    have ht0 : t = 0 := by simp [htdef, hb1]
    simp only [ht0, bind_pure]
    rw [show (#[1] : Array ℕ)[0]? = some 1 from rfl]
    exact ⟨_, Stp.writeRef_own C A kA a f1 Z env (fr "r.t2") [1] mem_t2
      (by simp [fr, Index.eval, Size.eval, hf1t2])
      (by intro y hy; simp at hy; subst hy; dsimp only [fr]; rw [wid_t2]; decide)⟩
  · intro hb0
    have ht1 : t = 1 := by simp [htdef, hb0]
    simp only [ht1, bind_pure]
    rw [show (#[1] : Array ℕ)[1]? = none from rfl]

end SelCheck

end Asm

end AdvancedCryptography.ExpLUT.Red

end
