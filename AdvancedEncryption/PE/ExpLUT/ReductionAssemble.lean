import PE.ExpLUT.ReductionAssembleSim

/-!
# Part 3 of the reduction: the assembly (`AssembleGoal`)

`assembleGoal`: from the oracle part (`OracleGoal`), the setup (`SetupGoal`) and the key law
(`KeyLaw`), the reduction realizes the simulated experiment against every adversary
(`RealizesC`). This is the analogue of the Regev reduction's `realizes_of`
(`SigabaNeoStd.Examples.Regev.ReductionAssemble`), on the generic simulation of
`SigabaNeoStd.Machines.Graph.ExpLUTXf.Sim`:

1. the program's runs are carried to the monads of laws (`runWith_eq_of_hom`, `run_eq_of_hom`);
2. the setup leaves the encoding of the initial state `{}` (`SetupGoal`);
3. the transformed body of the adversary's algorithm simulates its body (`run_top`, with
   `OracleSim` from `OracleGoal` and the invariant `Good`);
4. the selection check fails exactly when no attribute was selected, where the experiment's
   output word `outWord` is empty (`run_selCheck`, `outWord_eq`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedEncryption.ExpLUT.Red

open SigabaNeo SigabaNeo.Graph SigabaNeo.Graph.OracleXf Cslib Dim Arch
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram

namespace Asm

/-! ### The constants are wide enough -/

namespace Consts'

variable (C : Consts)

set_option maxRecDepth 100000

theorem o_W : C.oenv "W" = 2 ^ C.oenv "b" := (Consts.oenv_eq C (x := "W") rfl).trans rfl
theorem o_M4 : C.oenv "M4" = 4 * C.oenv "K" := (Consts.oenv_eq C (x := "M4") rfl).trans rfl
theorem o_AD : C.oenv "AD" = 16 * C.oenv "K" * C.oenv "K" * C.oenv "K" :=
  (Consts.oenv_eq C (x := "AD") rfl).trans rfl
theorem o_CD : C.oenv "CD" = 8 * C.oenv "K" * C.oenv "K" * C.oenv "K" :=
  (Consts.oenv_eq C (x := "CD") rfl).trans rfl
theorem o_oH : C.oenv "oH" = 2 * C.oenv "BC" := (Consts.oenv_eq C (x := "oH") rfl).trans rfl
theorem o_oa : C.oenv "oa" = C.oenv "oH" + C.oenv "J2" * C.oenv "M4" :=
  (Consts.oenv_eq C (x := "oa") rfl).trans rfl
theorem o_oA0 : C.oenv "oA0" = C.oenv "oa" + C.κ * C.oenv "C2" :=
  (Consts.oenv_eq C (x := "oA0") rfl).trans rfl
theorem o_oAin : C.oenv "oAin" = C.oenv "oA0" + C.oenv "M4" :=
  (Consts.oenv_eq C (x := "oAin") rfl).trans rfl
theorem o_oAaut : C.oenv "oAaut" = C.oenv "oAin" + C.κ * C.oenv "AD" :=
  (Consts.oenv_eq C (x := "oAaut") rfl).trans rfl
theorem o_od : C.oenv "od" = C.oenv "oAaut" + C.oenv "b" * C.oenv "AD" :=
  (Consts.oenv_eq C (x := "od") rfl).trans rfl
theorem o_P : C.oenv "P" = C.oenv "od" + 2 := (Consts.oenv_eq C (x := "P") rfl).trans rfl
theorem o_ch : C.oenv "ch" = C.oenv "BC" := (Consts.oenv_eq C (x := "ch") rfl).trans rfl
theorem o_cca : C.oenv "cca" = C.oenv "ch" + C.oenv "J2" * C.oenv "C2" :=
  (Consts.oenv_eq C (x := "cca") rfl).trans rfl
theorem o_ccb : C.oenv "ccb" = C.oenv "cca" + C.oenv "b" * C.oenv "CD" :=
  (Consts.oenv_eq C (x := "ccb") rfl).trans rfl
theorem o_cci : C.oenv "cci" = C.oenv "ccb" + C.κ * C.oenv "C2" :=
  (Consts.oenv_eq C (x := "cci") rfl).trans rfl
theorem o_cc0 : C.oenv "cc0" = C.oenv "cci" + C.κ * C.oenv "CD" :=
  (Consts.oenv_eq C (x := "cc0") rfl).trans rfl
theorem o_ccm : C.oenv "ccm" = C.oenv "cc0" + C.oenv "C2" :=
  (Consts.oenv_eq C (x := "ccm") rfl).trans rfl
theorem o_Cc : C.oenv "Cc" = C.oenv "ccm" + 1 := (Consts.oenv_eq C (x := "Cc") rfl).trans rfl
theorem o_kE : C.oenv "kE" = C.oenv "W" * C.oenv "BC" := (Consts.oenv_eq C (x := "kE") rfl).trans rfl
theorem o_kL : C.oenv "kL" = C.oenv "kE" + C.oenv "W" * C.oenv "J2" * C.oenv "C2" :=
  (Consts.oenv_eq C (x := "kL") rfl).trans rfl
theorem o_KC : C.oenv "KC" = C.oenv "kL" + C.oenv "C2" := (Consts.oenv_eq C (x := "KC") rfl).trans rfl
theorem o_RB : C.oenv "RB" = C.oenv "N" * C.oenv "K" := (Consts.oenv_eq C (x := "RB") rfl).trans rfl
theorem o_Lmpk : C.oenv "Lmpk" = C.oenv "P" * C.oenv "RB" :=
  (Consts.oenv_eq C (x := "Lmpk") rfl).trans rfl
theorem o_Lct : C.oenv "Lct" = C.oenv "Cc" * C.oenv "RB" :=
  (Consts.oenv_eq C (x := "Lct") rfl).trans rfl
theorem o_Lsk : C.oenv "Lsk" = C.oenv "Lmpk" + C.oenv "KC" * C.oenv "RB" :=
  (Consts.oenv_eq C (x := "Lsk") rfl).trans rfl
theorem o_Lans : C.oenv "Lans" = C.oenv "Lsk" + C.oenv "Lct" :=
  (Consts.oenv_eq C (x := "Lans") rfl).trans rfl

/-- The length of the answer buffer depends only on the width `S` and the index `κ`. -/
theorem Lans_indep (C C' : Consts) (hS : C.S = C'.S) (hk : C.κ = C'.κ) : C.Lans = C'.Lans := by
  unfold Consts.Lans
  simp only [o_Lans, o_Lsk, o_Lct, o_Lmpk, o_KC, o_RB, o_kL, o_kE, o_Cc, o_ccm, o_cc0, o_cci,
    o_ccb, o_cca, o_ch, o_P, o_od, o_oAaut, o_oAin, o_oA0, o_oa, o_oH, o_CD, o_AD, o_M4, o_W,
    Consts.oenv_BC', Consts.oenv_J2', Consts.oenv_C2', Consts.oenv_mb', Consts.oenv_K',
    Consts.oenv_N', Consts.oenv_e', Consts.oenv_u', Consts.oenv_b', Consts.oenv_S, hS, hk]

end Consts'

theorem lt_two_pow_add (X : ℕ) : X < 2 ^ (X + 8) :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem Nx_indep (C C' : Consts) (hS : C.S = C'.S) (hk : C.κ = C'.κ) : C.Nx = C'.Nx := by
  unfold Consts.Nx Consts.nRes Consts.nB Consts.D; rw [hS, hk]

theorem inpLen_indep (C C' : Consts) (hk : C.κ = C'.κ) : C.inpLen = C'.inpLen := by
  unfold Consts.inpLen Consts.inp; rw [hk]

theorem wide_of (C : Consts) (X : ℕ) (hX : C.L + C.Lans + C.Nx + C.inpLen + 8 * C.κ = X)
    (hW : C.W = X + 8) : WideEnough C := by
  unfold WideEnough
  rw [hX, hW]
  exact lt_two_pow_add X

/-- The constants of the reduction are wide enough. -/
theorem consts_wide (S κ : ℕ) (A : Program 3) : WideEnough (consts S κ A) := by
  refine wide_of (consts S κ A) (({ S, κ, L := A.cost + 1, W := 0 } : Consts).L +
    ({ S, κ, L := A.cost + 1, W := 0 } : Consts).Lans +
    ({ S, κ, L := A.cost + 1, W := 0 } : Consts).Nx +
    ({ S, κ, L := A.cost + 1, W := 0 } : Consts).inpLen + 8 * κ) ?_ rfl
  have hL : (consts S κ A).L = ({ S, κ, L := A.cost + 1, W := 0 } : Consts).L := rfl
  have hk : (consts S κ A).κ = κ := rfl
  rw [hL, Consts'.Lans_indep (consts S κ A) ({ S, κ, L := A.cost + 1, W := 0 } : Consts) rfl rfl,
    Nx_indep (consts S κ A) ({ S, κ, L := A.cost + 1, W := 0 } : Consts) rfl rfl,
    inpLen_indep (consts S κ A) ({ S, κ, L := A.cost + 1, W := 0 } : Consts) rfl, hk]

/-! ### The reduction's input buffers -/

section Inputs

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

theorem buffer?_own (x : String) (hx : x ∈ Stp.ownNames) (k : ℕ) (e : String → ℕ) :
    ∃ b, (rgraph C A kA a).buffer? x = some b ∧ b.length.eval k e = Stp.ownLen C x ∧
      b.width.eval k e = Stp.ownWidth C x := by
  rw [Stp.buffer?_rgraph_own C A kA a x hx]
  rw [← Stp.names_ownBuffers C] at hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  refine ⟨b, Stp.find?_own C b hb, ?_, ?_⟩
  · rw [(Stp.own_const C b hb k e).2, Stp.ownLen_mem C b hb]
  · rw [(Stp.own_const C b hb k e).1]
    simp [Stp.ownWidth, Stp.find?_own C b hb]

theorem mem_x : "r.x" ∈ Stp.ownNames := by
  simp only [Stp.ownNames, List.mem_append]; left; decide
theorem mem_xl : "r.xl" ∈ Stp.ownNames := by
  simp only [Stp.ownNames, List.mem_append]; left; decide

theorem shapes_rgraph_in :
    Program.shapes (rgraph C A kA a) kA ["r.x", "r.xl"] = [(C.Nx, 1), (1, C.W)] := by
  obtain ⟨bx, hbx, hlx, hwx⟩ := buffer?_own C A kA a "r.x" mem_x kA ((rgraph C A kA a).sizeEnv kA)
  obtain ⟨bl, hbl, hll, hwl⟩ := buffer?_own C A kA a "r.xl" mem_xl kA
    ((rgraph C A kA a).sizeEnv kA)
  simp only [Program.shapes_eq, List.map_cons, List.map_nil, hbx, hbl, Option.map_some,
    Option.getD_some, hlx, hwx, hll, hwl, Stp.len_x, Stp.wid_x, Stp.len_xl, Stp.wid_xl,
    Consts.oenv_Nx, Consts.oenv_Wq]

theorem progIns_rgraph (x : List Bool) :
    progIns (rgraph C A kA a) kA (mainAlg C A kA a) x =
      (Program.wordIn [(C.Nx, 1), (1, C.W)] x).map List.toArray := by
  simp only [progIns, show (mainAlg C A kA a).inputs = ["r.x", "r.xl"] from rfl,
    shapes_rgraph_in]

theorem ofBitsBE_lt_two (c : List Bool) (h : c.length = 1) : Program.ofBitsBE c < 2 ^ 1 := by
  have := SigabaNeo.Examples.Regev.ofBits_lt c
  rw [h] at this
  exact this

theorem fit_redInputs (inst : Bridge.CInst C.D) :
    (rgraph C A kA a).inputsFit kA ["r.x", "r.xl"] (redInputs C inst) = true := by
  obtain ⟨bx, hbx, hlx, hwx⟩ := buffer?_own C A kA a "r.x" mem_x kA ((rgraph C A kA a).sizeEnv kA)
  obtain ⟨bl, hbl, hll, hwl⟩ := buffer?_own C A kA a "r.xl" mem_xl kA
    ((rgraph C A kA a).sizeEnv kA)
  simp only [Implementation.inputsFit, redInputs, Program.wordIn, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, hbx, hbl,
    hlx, hwx, hll, hwl, Stp.len_x, Stp.wid_x, Stp.len_xl, Stp.wid_xl, Consts.oenv_Nx,
    Consts.oenv_Wq]
  simp only [Bool.and_eq_true, beq_iff_eq, List.size_toArray, List.length_map, List.length_range,
    List.all_eq_true, decide_eq_true_eq, List.mem_map, List.mem_range, List.toList_toArray,
    List.length_singleton, List.mem_singleton]
  refine ⟨⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
  · rintro _ ⟨k, -, rfl⟩
    refine ofBitsBE_lt_two _ ?_
    simp only [List.length_append, List.length_replicate, List.length_take]
    omega
  · rintro _ ⟨k, -, rfl⟩
    split_ifs
    · exact Nat.mod_lt _ (by positivity)
    · positivity

end Inputs

/-! ### Reading the outputs -/

theorem mapM_get_own (C : Consts) (f : String → Array ℕ) (s : Store) (bs : List String) :
    ((bs.map (ap ++ ·)).mapM (Store.get (Stp.own C f s)) : Red.NB (List (Array ℕ))) =
      bs.mapM (Store.get s) := by
  rw [List.mapM_map]
  congr 1
  funext b
  refine get_prefixed' (fun e he => ?_) s b
  simp only [SigabaNeo.Examples.Regev.Red.byName, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact Stp.fresh_own C x hx

theorem run_mapM_get_NA {St : Type} (s : Store) (bs : List String) (st : St) :
    ((bs.mapM (Store.get s) : OracleXf.NA St (List (Array ℕ)))).run.run st =
      ((bs.mapM (Store.get s) : Red.NB (List (Array ℕ)))).run.map (·, st) := by
  rw [← run_liftB]
  congr 2
  show _ = (ψ (St := St)).f _
  rw [(ψ (St := St)).map_mapM]
  congr 1
  funext b
  rw [(ψ (St := St)).map_get]

/-! ### The encoding of a state -/

section Enc

variable (C : Consts) (inst : Bridge.CInst C.D) (il : ℕ)

/-- The own buffers of the encoding of the state `st`. -/
def fS (st : St C.κ) (x : String) : Array ℕ :=
  match ownVal C inst il st x with
  | some v => v.toArray
  | none => Array.replicate (Stp.ownLen C x) 0

theorem E_own (st : St C.κ) : E C inst il st = SigabaNeo.Examples.Regev.Red.byName (ownBuffers C)
    (fS C inst il st) := by
  unfold E SigabaNeo.Examples.Regev.Red.byName
  refine List.map_congr_left fun b hb => ?_
  simp only [fS]
  split <;> rename_i h <;> simp only [h, Stp.ownLen_mem C b hb]

theorem fS_one1 (st : St C.κ) : fS C inst il st "r.one1" = #[1] := by simp [fS, ownVal]
theorem fS_sel (st : St C.κ) : fS C inst il st "r.sel" = #[st.attr.isSome.toNat] := by
  simp [fS, ownVal]
theorem fS_t (st : St C.κ) : (fS C inst il st "r.t").size = 1 := by
  simp [fS, ownVal, len_t]
theorem fS_t2 (st : St C.κ) : (fS C inst il st "r.t2").size = 1 := by
  simp [fS, ownVal, len_t2]

end Enc

/-! ### The experiment's output word -/

theorem fromBits_true (κ : ℕ) :
    (SigabaNeo.DSL.HasBits.fromBits [true] : Option (Growing.univ κ).Attr) = none := by
  unfold SigabaNeo.DSL.HasBits.fromBits
  split
  · rename_i h
    exfalso
    obtain ⟨x, hx⟩ := h
    have := congrArg List.length hx
    change (Growing.encAttribute κ x).length = 1 at this
    have h2 : (Growing.encAttribute κ x).length = 8 * κ := Growing.attribute_length (n := κ) x
    omega
  · rfl

theorem outWord_eq (κ : ℕ) (o : List Bool × Option (Growing.univ κ).Attr ×
    Option (Growing.univ κ).Msg × Bool) :
    outWord (Growing.univ κ) o = if o.2.1.isSome then o.1 else [] := by
  simp [outWord, fromBits_true]

/-! ### The realization -/

section Main

variable (S : ℕ) (hS : 0 < S)
  (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool))

theorem length_wordIn (shapes : List (ℕ × ℕ)) (x : List Bool) :
    (Program.wordIn shapes x).length = shapes.length := by
  cases shapes with
  | nil => rfl
  | cons s rest => simp [Program.wordIn]

theorem length_progIns (impl : Implementation) (κ : ℕ) (a : Algorithm) (x : List Bool) :
    (progIns impl κ a x).length = a.inputs.length := by
  simp [progIns, length_wordIn, Program.shapes]

theorem run_empty (x : List Bool) : emptyProgram.run x = PMF.pure [] := by
  simp [emptyProgram, Program.run, Program.runWith, Program.runOracle, Implementation.algorithm?,
    ProbOracleComp.runWith_pure]

theorem simInstC_eq (κ : ℕ) (A : Program 3) (inst : Bridge.CInst (dims S κ)) :
    simInstC S κ hS (keyW κ) A inst =
      (A.runWith (oracleR (specC S κ hS (keyW κ) inst)) (pwOf κ) {}).map
        fun q => outWord (Growing.univ κ) (Generic.obs q) := by
  unfold simInstC Program.runWith
  rw [PMF.map_comp]
  rfl

theorem simInstC_of_none (κ : ℕ) (A : Program 3) (inst : Bridge.CInst (dims S κ))
    (ha : A.graph.algorithm? A.alg = none) : simInstC S κ hS (keyW κ) A inst = PMF.pure [] := by
  unfold simInstC
  simp [Program.runOracle, ha, ProbOracleComp.runWith_pure, outWord_eq, Generic.obs]

theorem simInstC_of_unfit (κ : ℕ) (A : Program 3) (inst : Bridge.CInst (dims S κ)) {a : Algorithm}
    (ha : A.graph.algorithm? A.alg = some a)
    (hfit : A.graph.inputsFit A.κ a.inputs (advInputs A.graph A.κ κ a) = false) :
    simInstC S κ hS (keyW κ) A inst = PMF.pure [] := by
  rw [simInstC_eq, runWith_eq_of_hom _ A ha, Implementation.run_of_algorithm? _ _ _ ha]
  have hf : A.graph.inputsFit A.κ a.inputs (progIns A.graph A.κ a (pwOf κ)) = false := hfit
  simp only [length_progIns, hf, guardM, decide_true, ite_true, Bool.false_eq_true, ite_false,
    pure_bind]
  rw [show (Alternative.failure : OracleXf.NA (St κ) _) >>= _ = Alternative.failure from
    failure_bind _]
  rw [runA_failure]
  simp [progOut, outWord_eq, Generic.obs]

theorem reduction_of_none (κ : ℕ) (A : Program 3) (ha : A.graph.algorithm? A.alg = none) :
    reduction S κ A = emptyProgram := by
  unfold reduction; simp only [ha]

theorem reduction_of_unfit (κ : ℕ) (A : Program 3) {a : Algorithm}
    (ha : A.graph.algorithm? A.alg = some a)
    (hfit : A.graph.inputsFit A.κ a.inputs (advInputs A.graph A.κ κ a) = false) :
    reduction S κ A = emptyProgram := by
  unfold reduction
  simp only [ha]
  have h' : A.graph.inputsFit A.κ a.inputs
      ((Program.wordIn (Program.shapes A.graph A.κ a.inputs) (pwOf κ)).map List.toArray) = false :=
    hfit
  simp only [h', Bool.false_eq_true, ite_false]

theorem reduction_of_fit (κ : ℕ) (A : Program 3) {a : Algorithm}
    (ha : A.graph.algorithm? A.alg = some a)
    (hfit : A.graph.inputsFit A.κ a.inputs (advInputs A.graph A.κ κ a) = true) :
    reduction S κ A = ⟨rgraph (consts S κ A) A.graph A.κ a, "main", A.κ⟩ := by
  unfold reduction
  simp only [ha]
  have h' : A.graph.inputsFit A.κ a.inputs
      ((Program.wordIn (Program.shapes A.graph A.κ a.inputs) (pwOf κ)).map List.toArray) = true :=
    hfit
  simp only [h', ite_true]

end Main

section Core

variable (S : ℕ) (hS : 0 < S)
  (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool))

theorem good_empty (C : Consts) : Good C ({} : St C.κ) := ⟨rfl, fun σ h => by cases h⟩

/-- **The hypothesis of the generic simulation**, from `OracleGoal`. -/
theorem oracleSim_red (hO : OracleGoal S hS keyW) (hK : KeyLaw S hS keyW) (κ : ℕ) (hκ : 1 ≤ κ)
    (A : Program 3) (a : Algorithm) (inst : Bridge.CInst (dims S κ)) (il : ℕ) :
    OracleSim A.graph (rgraph (consts S κ A) A.graph A.κ a) A.κ (handle (consts S κ A) (opre A.graph))
      (E (consts S κ A) inst il) (HAof (oracleR (specC S κ hS (keyW κ) inst))) HBof
      (Good (consts S κ A)) (consts S κ A).L := by
  refine oracleSim_of ?_ ?_
  · intro o ins outs env st s hst hreg
    exact hO (consts S κ A) rfl A.graph A.κ a inst il o ins outs env st s
      (Nat.le_add_left 1 A.cost) hκ (consts_wide S κ A)
      hst hK (fun rc hrc => hreg rc (List.mem_append_left _ (List.mem_of_mem_take hrc)))
  · intro o ins outs env st s hst _
    exact pres_oracle A.graph A.κ _ (pres_HAof _ (oracleR_good S κ hS (keyW κ) inst)) o ins outs
      env s st hst

theorem exactWork_le_cost (A : Program 3) {a : Algorithm} (ha : A.graph.algorithm? A.alg = some a) :
    Program.exactWork A.graph A.κ (A.graph.body a) (A.graph.sizeEnv A.κ) + 1 ≤ A.cost := by
  unfold Program.cost
  rw [ha]
  dsimp only
  omega

theorem progOut_rgraph (C : Consts) (G : Implementation) (kA : ℕ) (a : Algorithm) :
    progOut (rgraph C G kA a) kA (mainAlg C G kA a) = progOut G kA a := by
  funext o
  cases o with
  | none => rfl
  | some ys =>
    simp only [progOut, show (mainAlg C G kA a).outputs = a.outputs.map (ap ++ ·) from rfl,
      shapes_rgraph_prefixed]

theorem realizes_fit (hO : OracleGoal S hS keyW) (hSet : SetupGoal) (hK : KeyLaw S hS keyW)
    (κ : ℕ) (hκ : 1 ≤ κ) (A : Program 3) {a : Algorithm} (ha : A.graph.algorithm? A.alg = some a)
    (hfit : A.graph.inputsFit A.κ a.inputs (advInputs A.graph A.κ κ a) = true)
    (inst : Bridge.CInst (dims S κ)) :
    (reduction S κ A).run (Bridge.enc (dims S κ) inst) = simInstC S κ hS (keyW κ) A inst := by
  rw [reduction_of_fit S κ A ha hfit,
    run_eq_of_hom _ (algorithm?_rgraph (consts S κ A) A.graph A.κ a),
    progIns_rgraph, Implementation.run_of_algorithm? _ _ _ (algorithm?_rgraph _ _ _ _)]
  dsimp only
  rw [simInstC_eq, runWith_eq_of_hom _ A ha, Implementation.run_of_algorithm? _ _ _ ha]
  have hred : List.map List.toArray (Program.wordIn [((consts S κ A).Nx, 1), (1, (consts S κ A).W)]
      (Bridge.enc (dims S κ) inst)) = redInputs (consts S κ A) inst := rfl
  have hins : (mainAlg (consts S κ A) A.graph A.κ a).inputs = ["r.x", "r.xl"] := rfl
  have hprog : progIns A.graph A.κ a (pwOf κ) = advInputs A.graph A.κ κ a := rfl
  have hlenB : (redInputs (consts S κ A) inst).length = ["r.x", "r.xl"].length := by
    simp [redInputs, Program.wordIn]
  have hlenA : (advInputs A.graph A.κ κ a).length = a.inputs.length := length_progIns _ _ _ _
  rw [hred, hins, hprog, fit_redInputs (consts S κ A) A.graph A.κ a inst, Body.body_rgraph, hfit,
    hlenB, hlenA]
  simp only [guardM, decide_true, ite_true, pure_bind, Node.run_seq, Node.runAll_cons,
    Node.runAll_nil]
  rw [show (HBof : Handler OracleXf.NB) = HB from rfl,
    hSet (consts S κ A) A.graph A.κ a inst (consts_wide S κ A) hfit, pure_bind]
  simp only [bind_assoc, bind_pure]
  have hL : Program.exactWork A.graph A.κ (A.graph.body a) (A.graph.sizeEnv A.κ) ≤
      (consts S κ A).L := by
    have := exactWork_le_cost A ha
    show _ ≤ A.cost + 1
    omega
  have hsim : (Node.run (rgraph (consts S κ A) A.graph A.κ a) A.κ HB
      (top A.graph (handle (consts S κ A) (opre A.graph)) (A.graph.body a))
      ((rgraph (consts S κ A) A.graph A.κ a).sizeEnv A.κ)
      (encS (consts S κ A) inst (ilOf (consts S κ A) a.inputs (Program.shapes A.graph A.κ a.inputs))
        {} (A.graph.initStore A.κ a.inputs (advInputs A.graph A.κ (consts S κ A).κ a)))).run =
      ((Node.run A.graph A.κ (HAof (oracleR (specC S κ hS (keyW κ) inst))) (A.graph.body a)
        (A.graph.sizeEnv A.κ) (A.graph.initStore A.κ a.inputs (advInputs A.graph A.κ κ a))).run.run
          {}).map fun q => q.1.map (encS (consts S κ A) inst
            (ilOf (consts S κ A) a.inputs (Program.shapes A.graph A.κ a.inputs)) q.2) :=
    run_top (fresh_E (consts S κ A) inst _) (hosts_rgraph (consts S κ A) A.graph A.κ a)
      (HAof_coins _) (oracleSim_red S hS keyW hO hK κ hκ A a inst _) (A.graph.body a)
      (A.graph.sizeEnv A.κ) hL {} (good_empty (consts S κ A)) _
  rw [runB_bind, hsim, PMF.bind_map, PMF.map_bind, runA_bind, PMF.map_bind, PMF.map_bind]
  apply pmf_bind_congr
  rintro ⟨o, st⟩ hq
  have hG : Good (consts S κ A) st :=
    good_top (fresh_E (consts S κ A) inst 0) (hosts_rgraph (consts S κ A) A.graph A.κ a)
      (HAof_coins _) (oracleSim_red S hS keyW hO hK κ hκ A a inst 0) (A.graph.body a)
      (A.graph.sizeEnv A.κ) hL {} (good_empty (consts S κ A)) _ _ hq
  rw [progOut_rgraph]
  cases o with
  | none => simp [progOut, outWord_eq, Generic.obs]
  | some s =>
    simp only [Function.comp, Option.map_some]
    rw [run_mapM_get_NA, PMF.map_comp, PMF.map_comp]
    rw [show encS (consts S κ A) inst (ilOf (consts S κ A) a.inputs
        (Program.shapes A.graph A.κ a.inputs)) st s = Stp.own (consts S κ A)
          (fS (consts S κ A) inst (ilOf (consts S κ A) a.inputs
            (Program.shapes A.graph A.κ a.inputs)) st) s by
      exact congrArg (· ++ Store.prefixed ap s) (E_own (consts S κ A) inst _ st)]
    have hsel := run_selCheck (consts S κ A) A.graph A.κ a (fS (consts S κ A) inst
      (ilOf (consts S κ A) a.inputs (Program.shapes A.graph A.κ a.inputs)) st) s
      ((rgraph (consts S κ A) A.graph A.κ a).sizeEnv A.κ) st.attr.isSome.toNat
      (Bool.toNat_le _) (fS_one1 _ _ _ _) (fS_sel _ _ _ _) (fS_t _ _ _ _) (fS_t2 _ _ _ _)
    cases hat : st.attr with
    | none =>
      rw [hat] at hsel
      rw [hsel.2 rfl, failure_bind]
      have key : ∀ (p : PMF (Option (List (Array ℕ)))) (f : Option (List (Array ℕ)) → List Bool),
          (∀ o, f o = []) → PMF.map f p = PMF.pure [] := by
        intro p f hf
        rw [show f = Function.const _ [] from funext hf, PMF.map_const]
      simp [outWord_eq, Generic.obs, hat, progOut]
      exact (key _ _ fun o => by simp [hat]).symm
    | some x =>
      rw [hat] at hsel
      obtain ⟨f', hf'⟩ := hsel.1 rfl
      rw [hf', pure_bind, show (mainAlg (consts S κ A) A.graph A.κ a).outputs =
        a.outputs.map (ap ++ ·) from rfl, mapM_get_own]
      congr 1
      funext r
      simp [outWord_eq, Generic.obs, hat]

end Core

end Asm

open Asm in
/-- **Part 3, the assembly**: from the oracle part, the setup and the key law, the reduction
realizes the simulated experiment against every adversary. -/
theorem assembleGoal (S : ℕ) (hS : 0 < S)
    (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) :
    AssembleGoal S hS keyW := by
  intro hO hSet hK κ hκ A inst
  rcases ha : A.graph.algorithm? A.alg with _ | a
  · rw [reduction_of_none S κ A ha, run_empty, simInstC_of_none S hS keyW κ A inst ha]
  · cases hfit : A.graph.inputsFit A.κ a.inputs (advInputs A.graph A.κ κ a)
    · rw [reduction_of_unfit S κ A ha hfit, run_empty,
        simInstC_of_unfit S hS keyW κ A inst ha hfit]
    · exact realizes_fit S hS keyW hO hSet hK κ hκ A ha hfit inst

end AdvancedEncryption.ExpLUT.Red

end
