import SigabaNeoStd.Lattices.PKE.Regev.Reduction.State
import SigabaNeoStd.Lattices.PKE.Regev.RunBase
import SigabaNeoStd.Lattices.PKE.Regev.GameWords

/-!
# Assembling the reduction's run

Generic facts that carry a program's run to a monad of laws (`Red.runWith_eq_of_hom`,
`Red.run_eq_of_hom`), given a map of monads that interprets the trusted handler.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

namespace SigabaNeo.Lattices.PKE.Regev.Red

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf

open SigabaNeo.Circuit Cslib
open Regev.Math (rows dim width)

section Hom

variable {m m' : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
  [Monad m'] [Alternative m'] [LawfulMonad m'] [LawfulFailure m'] (φ : FailHom m m')

/-- A map of monads commutes with the run of an algorithm. -/
theorem Implementation.run_hom' (impl : Implementation) (κ : ℕ) (H : Handler m) (alg : String)
    (xs : List (Array ℕ)) : φ.f (impl.run κ H alg xs) = impl.run κ (H.hom φ) alg xs := by
  cases h : impl.algorithm? alg with
  | none =>
    rw [Implementation.run_of_algorithm?_none impl κ H h,
      Implementation.run_of_algorithm?_none impl κ (H.hom φ) h, φ.map_failure]
  | some a =>
    rw [Implementation.run_of_algorithm? impl κ H h, Implementation.run_of_algorithm? impl κ _ h]
    simp only [φ.map_bind, φ.map_guardM, Node.run_hom, φ.map_mapM, φ.map_get]

end Hom

/-- The output word of a run. -/
def outWord (impl : Implementation) (κ : ℕ) (a : Algorithm) : Option (List (Array ℕ)) → List Bool
  | some ys => Program.wordOf (ys.map Array.toList |>.zip ((Program.shapes impl κ a.outputs).map (·.2)))
  | none => []

/-- The input arrays of an algorithm on the word `x`. -/
def inArrays (impl : Implementation) (κ : ℕ) (a : Algorithm) (x : List Bool) : List (Array ℕ) :=
  (Program.wordIn (Program.shapes impl κ a.inputs) x).map List.toArray

/-- The run of a program against a stateful oracle, through a map of monads that interprets
`ProbOracleComp.runWith`. -/
theorem runWith_eq_of_hom {n : ℕ} {σ : Type} (O : Fin n × List Bool → StateT σ PMF (List Bool))
    (φ : FailHom (OptionT (ProbOracleComp (Program.Spec n))) (OptionT (StateT σ PMF)))
    (hφ : ∀ {α : Type} (x : OptionT (ProbOracleComp (Program.Spec n)) α) (st : σ),
      (φ.f x).run.run st = ProbOracleComp.runWith O x.run st)
    (P : Program n) {a : Algorithm} (ha : P.circuit.algorithm? P.alg = some a) (x : List Bool)
    (s : σ) :
    P.runWith O x s =
      ((P.circuit.run P.κ (Program.handler.hom φ) P.alg (inArrays P.circuit P.κ a x)).run.run s).map
        fun q => (outWord P.circuit P.κ a q.1, q.2) := by
  unfold Program.runWith Program.runOracle
  simp only [ha]
  rw [ProbOracleComp.runWith_bind, ← Implementation.run_hom', hφ]
  rw [PMF.map]
  congr 1
  funext q
  obtain ⟨r, s'⟩ := q
  cases r <;> simp [outWord, inArrays, ProbOracleComp.runWith_pure]

/-- The run of a program without channels, through a map of monads that interprets it. -/
theorem run_eq_of_hom (φ : FailHom (OptionT (ProbOracleComp (Program.Spec 0))) NB)
    (hφ : ∀ {α : Type} (x : OptionT (ProbOracleComp (Program.Spec 0)) α),
      (φ.f x).run = (ProbOracleComp.runWith (fun q => q.1.elim0) x.run ()).map Prod.fst)
    (P : Program) {a : Algorithm} (ha : P.circuit.algorithm? P.alg = some a) (x : List Bool) :
    P.run x = ((P.circuit.run P.κ (Program.handler.hom φ) P.alg (inArrays P.circuit P.κ a x)).run).map
      (outWord P.circuit P.κ a) := by
  unfold Program.run Program.runWith Program.runOracle
  simp only [ha]
  rw [ProbOracleComp.runWith_bind, ← Implementation.run_hom', hφ, PMF.map_comp, PMF.map,
    PMF.map, PMF.bind_bind]
  congr 1
  funext q
  obtain ⟨r, u⟩ := q
  cases r <;> simp [outWord, inArrays, ProbOracleComp.runWith_pure]

/-! ### The circuit of the reduction -/

section Circuit

variable (C : Consts) (G : Implementation) (kA : ℕ) (a : Algorithm)

theorem fresh_own : ∀ b ∈ ownBuffers C C.κ, Fresh ap b.name := by
  intro b hb
  simp only [ownBuffers, scratch, cbuf, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

theorem fresh_E (p : Regev.Math.Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ) :
    ∀ st, ∀ e ∈ E C p ρ il st, Fresh ap e.1 := by
  intro st e he
  simp only [E, List.mem_map] at he
  obtain ⟨b, hb, rfl⟩ := he
  exact fresh_own C b hb

theorem hosts_rcircuit : HostsBuffers (rcircuit C G kA a) G ap := by
  intro b
  have h1 : (ownBuffers C C.κ).find? (fun x => x.name == ap ++ b) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simpa using (fresh_own C x hx).ne_append b
  have h2 : (G.buffers.map (Buffer.prefixed ap)).find? (fun x => x.name == ap ++ b) =
      (G.buffers.find? (fun x => x.name == b)).map (Buffer.prefixed ap) := by
    rw [List.find?_map]
    congr 1
    congr 1
    funext x
    simp [Buffer.prefixed, Function.comp, append_left_inj']
  simp only [Implementation.buffer?, rcircuit, List.find?_append, h1, h2, Option.none_or]

theorem algorithm?_rcircuit : (rcircuit C G kA a).algorithm? "main" = some (mainAlg C G kA a) := by
  simp [Implementation.algorithm?, rcircuit, mainAlg]

theorem sizeEnv_rcircuit : (rcircuit C G kA a).sizeEnv kA = G.sizeEnv kA := rfl

theorem shapes_rcircuit_prefixed (bs : List String) :
    Program.shapes (rcircuit C G kA a) kA (bs.map (ap ++ ·)) = Program.shapes G kA bs := by
  simp only [Program.shapes_eq, List.map_map, Function.comp_def, sizeEnv_rcircuit]
  congr 1
  funext b
  rw [hosts_rcircuit C G kA a b]
  cases G.buffer? b <;> rfl

end Circuit

/-! ### Reading the outputs -/

theorem mapM_get_encS (E' : Store) (hE : ∀ e ∈ E', Fresh ap e.1) (s : Store) (bs : List String) :
    ((bs.map (ap ++ ·)).mapM (Store.get (E' ++ s.prefixed ap)) : NB (List (Array ℕ))) =
      bs.mapM (Store.get s) := by
  rw [List.mapM_map]
  congr 1
  funext b
  exact get_prefixed' hE s b

theorem run_mapM_get_NA (s : Store) (bs : List String) (st : SimState) :
    ((bs.mapM (Store.get s) : NA (List (Array ℕ)))).run.run st =
      ((bs.mapM (Store.get s) : NB (List (Array ℕ)))).run.map (·, st) := by
  rw [← run_liftB]
  congr 2
  show _ = ψ.f _
  rw [ψ.map_mapM]
  congr 1
  funext b
  rw [ψ.map_get]

/-! ### The core of the simulation, for one seed -/

section Core

variable (C : Consts) (G : Implementation) (kA : ℕ) (a : Algorithm)
  (p : Regev.Math.Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)

/-- From the encoding of the initial game state and the adversary's initial store, the
transformed body followed by the reading of the outputs has the law of the adversary's run
against the simulated game. -/
theorem core (hO : OracleGoal) (hW : WideEnough C) (hρ : ρ.length = C.κ)
    (hL : Program.exactWork G kA (G.body a) (G.sizeEnv kA) ≤ C.L)
    (hQ : 1 + Program.exactWork G kA (G.body a) (G.sizeEnv kA) ≤ C.Q)
    (st₀ : SimState) (hst : Good C st₀) (hμ : tableLen st₀ = 1) (s₀ : Store) :
    ((Node.run (rcircuit C G kA a) kA HB (top G (handle C (jv G)) (G.body a)) (G.sizeEnv kA)
        (encS (E C p ρ il) st₀ s₀) >>= fun s =>
          (mainAlg C G kA a).outputs.mapM (Store.get s) : NB _)).run.map
        (outWord (rcircuit C G kA a) kA (mainAlg C G kA a)) =
      PMF.map (fun q => outWord G kA a q.1)
        (((Node.run G kA (HA (simHandler C.κ C.bit p ρ)) (G.body a) (G.sizeEnv kA) s₀ >>= fun s =>
          a.outputs.mapM (Store.get s) : NA _)).run.run st₀) := by
  have hsim := sim_node (A := G) (B := rcircuit C G kA a) (κA := kA) (R := handle C (jv G))
    (E := E C p ρ il) (HA := HA (simHandler C.κ C.bit p ρ)) (HB := HB) (G := Good C)
    (μ := tableLen) (Q := C.Q) (L := Program.exactWork G kA (G.body a) (G.sizeEnv kA))
    (fresh_E C p ρ il) (hosts_rcircuit C G kA a) (HA_coins _)
    (hO C G kA a p ρ il _ hW hL hρ) (G.body a) (G.sizeEnv kA) le_rfl
  obtain ⟨e1, -⟩ := hsim s₀ st₀ hst (by omega)
  rw [runB_bind, e1, runA_bind, PMF.bind_map, PMF.map_bind, PMF.map_bind]
  congr 1
  funext q
  obtain ⟨o, st'⟩ := q
  cases o with
  | none => simp [outWord]
  | some s =>
    simp only [Function.comp, Option.map_some]
    rw [run_mapM_get_NA, PMF.map_comp]
    simp only [encS, mainAlg]
    rw [mapM_get_encS _ (fresh_E C p ρ il st') s a.outputs]
    congr 1
    funext r
    cases r with
    | none => rfl
    | some ys =>
      simp only [outWord, Function.comp]
      rw [shapes_rcircuit_prefixed]

end Core

/-! ### Inputs -/

theorem length_inArrays (impl : Implementation) (κ : ℕ) (a : Algorithm) (x : List Bool) :
    (inArrays impl κ a x).length = a.inputs.length := by
  simp [inArrays, Program.shapes]
  cases a.inputs <;> simp [Program.wordIn]

theorem length_wordIn (shapes : List (ℕ × ℕ)) (x : List Bool) :
    (Program.wordIn shapes x).length = shapes.length := by
  cases shapes with
  | nil => rfl
  | cons s rest => simp [Program.wordIn]

theorem two_mul_lt_two_pow {n : ℕ} (h : 3 ≤ n) : 2 * n < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem consts_wide (κ : ℕ) (A : Program 5) (b : Bool) : WideEnough (consts κ A b) := by
  have hK : 1 ≤ width κ := by rw [width_eq]; omega
  have hX : 8 ≤ 8 * (rows κ + 1) * (dim κ + 1) * (width κ + 2) := by
    have : 1 ≤ (rows κ + 1) * (dim κ + 1) * (width κ + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have h3 : 3 ≤ (consts κ A b).W := by
    simp only [consts, instanceBound]; omega
  refine lt_of_le_of_lt ?_ (two_mul_lt_two_pow h3)
  simp only [WideEnough, consts, Consts.Lans, Consts.Z, Consts.Nx, Consts.PK, Consts.CT,
    Consts.V, Consts.m, Consts.n, Consts.K]
  nlinarith [Nat.zero_le (rows κ), Nat.zero_le (dim κ), Nat.zero_le (A.cost),
    Nat.le_mul_of_pos_right (rows κ) hK, Nat.le_mul_of_pos_right (dim κ) hK]

section Red

variable (C : Consts) (G : Implementation) (kA : ℕ) (a : Algorithm)
  (p : Regev.Math.Public (rows C.κ) (dim C.κ) (width C.κ))

theorem inArrays_rcircuit (x : List Bool) :
    inArrays (rcircuit C G kA a) kA (mainAlg C G kA a) x =
      (Program.wordIn [(C.Nx, 1), (1, C.W)] x).map List.toArray := by
  simp [inArrays, mainAlg, Program.shapes_eq, Implementation.buffer?, rcircuit, ownBuffers, cbuf,
    Size.eval]

theorem fit_redInputs :
    (rcircuit C G kA a).inputsFit kA ["r.x", "r.xl"] (redInputs C p) = true := by
  simp only [Implementation.inputsFit, redInputs, Program.wordIn, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true]
  simp only [Implementation.buffer?, rcircuit, ownBuffers, cbuf, List.cons_append,
    List.find?_cons, beq_self_eq_true, Size.eval]
  simp only [Bool.and_eq_true, beq_iff_eq, List.size_toArray, List.length_map, List.length_range,
    List.all_eq_true, decide_eq_true_eq, List.mem_map, List.mem_range]
  refine ⟨⟨trivial, ?_⟩, ?_⟩
  · rintro _ ⟨k, -, rfl⟩
    have := ofBits_lt ((List.drop (k * 1) (Regev.Math.instanceWord p)).take 1 ++
      List.replicate (1 - ((List.drop (k * 1) (Regev.Math.instanceWord p)).take 1).length) false)
    have hl : ((List.drop (k * 1) (Regev.Math.instanceWord p)).take 1 ++
        List.replicate (1 - ((List.drop (k * 1) (Regev.Math.instanceWord p)).take 1).length)
          false).length = 1 := by
      simp only [List.length_append, List.length_replicate, List.length_take]; omega
    rw [hl] at this
    exact decide_eq_true this
  · have h : ("r.x" == "r.xl") = false := by decide
    simp only [h, Size.eval]
    simp [Nat.mod_lt]

end Red

/-! ### The realization -/

section Main

variable (φA : ∀ O : Fin 5 × List Bool → StateT SimState PMF (List Bool),
    FailHom (OptionT (ProbOracleComp (Program.Spec 5))) NA)
  (hφA : ∀ (O : Fin 5 × List Bool → StateT SimState PMF (List Bool)) {α : Type}
    (x : OptionT (ProbOracleComp (Program.Spec 5)) α) (st : SimState),
    ((φA O).f x).run.run st = ProbOracleComp.runWith O x.run st)
  (hHA : ∀ O, Program.handler.hom (φA O) = HA O)
  (φB : FailHom (OptionT (ProbOracleComp (Program.Spec 0))) NB)
  (hφB : ∀ {α : Type} (x : OptionT (ProbOracleComp (Program.Spec 0)) α),
    (φB.f x).run = (ProbOracleComp.runWith (fun q => q.1.elim0) x.run ()).map Prod.fst)
  (hHB : Program.handler.hom φB = HB)

theorem run_empty (x : List Bool) :
    Program.run (⟨{ name := "empty", buffers := [], algorithms := [] }, "main", 0⟩ : Program) x =
      PMF.pure [] := by
  simp [Program.run, Program.runWith, Program.runOracle, Implementation.algorithm?,
    ProbOracleComp.runWith_pure]

theorem simulate_of_none (κ : ℕ) (A : Program 5) (b : Bool)
    (p : Regev.Math.Public (rows κ) (dim κ) (width κ)) (ha : A.circuit.algorithm? A.alg = none) :
    simulate κ A b p = PMF.pure [] := by
  unfold simulate
  simp [Program.runWith, Program.runOracle, ha, ProbOracleComp.runWith_pure]

include hφA hHA in
theorem runWith_A (κ : ℕ) (A : Program 5) (b : Bool)
    (p : Regev.Math.Public (rows κ) (dim κ) (width κ)) (ρ : List Bool) {a : Algorithm}
    (ha : A.circuit.algorithm? A.alg = some a) (st : SimState) :
    A.runWith (simHandler κ b p ρ) (input κ) st =
      ((A.circuit.run A.κ (HA (simHandler κ b p ρ)) A.alg (inArrays A.circuit A.κ a (input κ))).run.run
        st).map fun q => (outWord A.circuit A.κ a q.1, q.2) := by
  rw [runWith_eq_of_hom _ (φA _) (hφA _) A ha, hHA]

include hφA hHA in
theorem simulate_of_unfit (κ : ℕ) (A : Program 5) (b : Bool)
    (p : Regev.Math.Public (rows κ) (dim κ) (width κ)) {a : Algorithm}
    (ha : A.circuit.algorithm? A.alg = some a)
    (hfit : A.circuit.inputsFit A.κ a.inputs (inArrays A.circuit A.κ a (input κ)) = false) :
    simulate κ A b p = PMF.pure [] := by
  unfold simulate
  have : ∀ ρ, (A.runWith (simHandler κ b p ρ) (input κ) { table := [(ρ, matWord p.1)] }).map
      Prod.fst = PMF.pure [] := by
    intro ρ
    rw [runWith_A φA hφA hHA κ A b p ρ ha, Implementation.run_of_algorithm? _ _ _ ha, hfit]
    have hlen : (inArrays A.circuit A.κ a (input κ)).length = a.inputs.length := by
      simp [inArrays, length_wordIn, Program.shapes]
    simp [guardM, hlen, Option.elimM, runA_failure, outWord]
  simp only [this, PMF.bind_const]

include hφA hHA in
theorem simulate_main (κ : ℕ) (A : Program 5) (b : Bool)
    (p : Regev.Math.Public (rows κ) (dim κ) (width κ)) {a : Algorithm}
    (ha : A.circuit.algorithm? A.alg = some a)
    (hfit : A.circuit.inputsFit A.κ a.inputs (inArrays A.circuit A.κ a (input κ)) = true) :
    simulate κ A b p = (seedLaw κ).bind fun ρ =>
      PMF.map (fun q => outWord A.circuit A.κ a q.1)
        (((Node.run A.circuit A.κ (HA (simHandler κ b p ρ)) (A.circuit.body a) (A.circuit.sizeEnv A.κ)
          (A.circuit.initStore A.κ a.inputs (inArrays A.circuit A.κ a (input κ))) >>= fun s =>
            a.outputs.mapM (Store.get s) : NA _)).run.run { table := [(ρ, matWord p.1)] }) := by
  unfold simulate
  congr 1
  funext ρ
  rw [runWith_A φA hφA hHA κ A b p ρ ha, Implementation.run_of_algorithm? _ _ _ ha, hfit,
    PMF.map_comp]
  simp [guardM, length_inArrays]
  rfl

include hφB hHB in
theorem reduction_main (hS : SetupGoal) (κ : ℕ) (A : Program 5) (b : Bool)
    (p : Regev.Math.Public (rows κ) (dim κ) (width κ)) {a : Algorithm}
    (ha : A.circuit.algorithm? A.alg = some a)
    (hfit : A.circuit.inputsFit A.κ a.inputs (inArrays A.circuit A.κ a (input κ)) = true) :
    (reduction κ A b).run (Regev.Math.instanceWord p) = (seedLaw κ).bind fun ρ =>
      ((Node.run (rcircuit (consts κ A b) A.circuit A.κ a) A.κ HB
          (top A.circuit (handle (consts κ A b) (jv A.circuit)) (A.circuit.body a))
          (A.circuit.sizeEnv A.κ)
          (encS (E (consts κ A b) p ρ (ilOf a.inputs (Program.shapes A.circuit A.κ a.inputs) κ))
            { table := [(ρ, matWord p.1)] }
            (A.circuit.initStore A.κ a.inputs (inArrays A.circuit A.κ a (input κ)))) >>= fun s =>
          (mainAlg (consts κ A b) A.circuit A.κ a).outputs.mapM (Store.get s) : NB _)).run.map
        (outWord (rcircuit (consts κ A b) A.circuit A.κ a) A.κ
          (mainAlg (consts κ A b) A.circuit A.κ a)) := by
  have hred : reduction κ A b = ⟨rcircuit (consts κ A b) A.circuit A.κ a, "main", A.κ⟩ := by
    unfold reduction
    simp only [ha]
    have : A.circuit.inputsFit A.κ a.inputs
        ((Program.wordIn (Program.shapes A.circuit A.κ a.inputs) (input κ)).map List.toArray) =
          true := hfit
    simp only [this, ite_true]
  have hmem : a ∈ A.circuit.algorithms := List.mem_of_find?_eq_some ha
  rw [hred, run_eq_of_hom φB hφB _ (algorithm?_rcircuit _ _ _ _), hHB, inArrays_rcircuit,
    Implementation.run_of_algorithm? _ _ _ (algorithm?_rcircuit _ _ _ _)]
  have hfitB : (rcircuit (consts κ A b) A.circuit A.κ a).inputsFit A.κ ["r.x", "r.xl"]
      (List.map List.toArray (Program.wordIn [((consts κ A b).Nx, 1), (1, (consts κ A b).W)]
        (Regev.Math.instanceWord p))) = true := fit_redInputs (consts κ A b) A.circuit A.κ a p
  have hset := hS (consts κ A b) A.circuit A.κ a p (consts_wide κ A b) (by simp [consts])
    (by simp [consts]) hfit
  rw [body_rcircuit _ _ _ _ hmem]
  simp only [redInputs, advInputs] at hset
  simp only [inArrays] at hset ⊢
  simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil]
  rw [show (mainAlg (consts κ A b) A.circuit A.κ a).inputs = ["r.x", "r.xl"] from rfl, hfitB]
  erw [hset]
  simp only [length_wordIn, List.length_map, List.length_cons, List.length_nil, guardM,
    decide_true, ite_true, pure_bind, bind_assoc, bind_pure, sizeEnv_rcircuit]
  rw [runB_bind, OptionT.run_lift]
  show PMF.map _ ((seedLaw κ).bind _ |>.bind _) = _
  rw [PMF.bind_bind, PMF.map_bind]
  congr 1
  funext ρ
  rw [show (pure (some ρ) : PMF (Option (List Bool))) = PMF.pure (some ρ) from rfl, PMF.pure_bind]
  rfl

theorem length_of_seedLaw {κ : ℕ} {ρ : List Bool} (h : ρ ∈ (seedLaw κ).support) : ρ.length = κ := by
  simp only [seedLaw, PMF.support_map, Set.mem_image] at h
  obtain ⟨f, -, rfl⟩ := h
  simp

include hφA hHA hφB hHB in
/-- `reduction κ A b` runs the simulation, given the three parts of the proof. -/
theorem realizes_of (hO : OracleGoal) (hS : SetupGoal) (κ : ℕ) (A : Program 5) (b : Bool) :
    Realizes κ A b (reduction κ A b) := by
  intro p
  rcases ha : A.circuit.algorithm? A.alg with _ | a
  · have : reduction κ A b = ⟨{ name := "empty", buffers := [], algorithms := [] }, "main", 0⟩ := by
      unfold reduction; simp only [ha]
    rw [this, run_empty, simulate_of_none κ A b p ha]
  · by_cases hfit : A.circuit.inputsFit A.κ a.inputs (inArrays A.circuit A.κ a (input κ)) = true
    · rw [reduction_main φB hφB hHB hS κ A b p ha hfit,
        simulate_main φA hφA hHA κ A b p ha hfit]
      apply pmf_bind_congr
      intro ρ hρ
      have hlen := length_of_seedLaw hρ
      have hc := A.exactWork_le_cost ha
      refine core (consts κ A b) A.circuit A.κ a p ρ _ hO (consts_wide κ A b) hlen
        (by simp only [consts]; omega) (by simp only [consts]; omega) _ ?_ rfl _
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      refine ⟨by simp only [consts]; omega, ?_⟩
      simp [length_matWord, consts, Consts.V, Regev.Math.matrixBits]
    · have : reduction κ A b = ⟨{ name := "empty", buffers := [], algorithms := [] }, "main", 0⟩ := by
        unfold reduction
        simp only [ha]
        have h' : A.circuit.inputsFit A.κ a.inputs
            ((Program.wordIn (Program.shapes A.circuit A.κ a.inputs) (input κ)).map List.toArray) =
              false := by simpa [inArrays] using hfit
        simp only [h']
        rfl
      rw [this, run_empty, simulate_of_unfit φA hφA hHA κ A b p ha (by simpa using hfit)]

end Main

/-! ### From the cost bound to `Efficient` -/

open Filter in
theorem poly_le_exp (c d e : ℕ) : ∀ᶠ κ in atTop, c * (κ + 1) ^ d * 2 ^ e ≤ 2 ^ (8 * κ) := by
  set M : ℕ := c * 2 ^ e * 2 ^ d
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 256)
  have hpos : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hpos), eventually_ge_atTop 1] with κ hκ h1
  have h256 : (0 : ℝ) < 256 ^ κ := by positivity
  have hlt : (κ : ℝ) ^ d * ((M : ℝ) + 1) < 256 ^ κ := by
    rw [div_lt_div_iff₀ h256 (by positivity), one_mul] at hκ
    linarith
  have hlt' : κ ^ d * (M + 1) < 2 ^ (8 * κ) := by
    have : (2 : ℕ) ^ (8 * κ) = 256 ^ κ := by rw [pow_mul]; norm_num
    rw [this]
    exact_mod_cast hlt
  have hk : (κ + 1) ^ d ≤ 2 ^ d * κ ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d
  calc c * (κ + 1) ^ d * 2 ^ e ≤ c * (2 ^ d * κ ^ d) * 2 ^ e := by gcongr
    _ = M * κ ^ d := by simp only [M]; ring
    _ ≤ κ ^ d * (M + 1) := by nlinarith [Nat.zero_le (κ ^ d)]
    _ ≤ 2 ^ (8 * κ) := hlt'.le

open Filter in
/-- `Efficient` from the realization and the cost bound. -/
theorem efficient_of (hR : ∀ κ A b, Realizes κ A b (reduction κ A b)) (hC : CostGoal) :
    Efficient := by
  obtain ⟨c, d, e, he, hcost⟩ := hC
  refine ⟨fun κ => c * (κ + 1) ^ d * 2 ^ e * 2 ^ (κ * e), ?_, ?_⟩
  · filter_upwards [poly_le_exp c d e] with κ h
    calc c * (κ + 1) ^ d * 2 ^ e * 2 ^ (κ * e) ≤ 2 ^ (8 * κ) * 2 ^ (20 * κ) := by
          refine Nat.mul_le_mul h (Nat.pow_le_pow_right (by norm_num) ?_)
          nlinarith
      _ = 2 ^ (28 * κ) := by rw [← pow_add]; ring_nf
  · refine Eventually.of_forall fun κ A hA b => ⟨reduction κ A b, hR κ A b, ?_⟩
    have h1 := hcost κ A b
    have hle : A.cost ≤ advCost κ A := Program.cost_le_costWith _ _
    have hpos : 1 ≤ A.cost := Program.one_le_cost A
    have hX : advCost κ A ≤ 2 ^ κ := hA
    set X := advCost κ A
    have h2 : (A.cost + 1) ^ e ≤ 2 ^ e * X ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) e
    have h3 : X ^ e ≤ X * 2 ^ (κ * e) := by
      calc X ^ e ≤ X ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = X * X ^ e := by ring
        _ ≤ X * (2 ^ κ) ^ e := by gcongr
        _ = X * 2 ^ (κ * e) := by rw [← pow_mul]
    calc (reduction κ A b).cost ≤ c * (κ + 1) ^ d * (A.cost + 1) ^ e := h1
      _ ≤ c * (κ + 1) ^ d * (2 ^ e * (X * 2 ^ (κ * e))) := by
          gcongr; exact h2.trans (by gcongr)
      _ = c * (κ + 1) ^ d * 2 ^ e * 2 ^ (κ * e) * X := by ring

end SigabaNeo.Lattices.PKE.Regev.Red
