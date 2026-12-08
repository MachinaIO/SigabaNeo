import PE.RingBTVW.LayerRowBounds
import PE.Utils.Game.HandlersPSize
import SigabaNeoStd.Machines.Inline.InitPerQuery

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Tape SigabaNeo.Inline PE.Generic PE.BranchingProgram Family
open Cslib Cslib.Probability
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private theorem runRowOracle {U : PE.Universe} {σ : Type} {m : ℕ}
    (sp : PE.Generic.Spec U σ) (A : Machine 3) (H : Fin 3 → Routine (m+3))
    (w input : List Bool) (enc : List Bool × GState U σ → List Bool)
    (inv : List Bool × GState U σ → Prop) (cap q₀ q₁ L : ℕ) (post : Machine)
    (init : inv (w,{})) (encoding : enc (w,{}) = w)
    (fits : ∀ s, inv s → (enc s).length ≤ cap)
    (handled : HandlesP A H (oracleW sp (fun _ => sp.setup)) enc inv q₀ q₁ L)
    (finish : ∀ (o : List Bool) s, o.length ≤ A.time → inv s → post.run (pairOut o (enc s)) =
      PMF.pure (postG (obs (o,s.2)))) :
    ((A.inlineOracleInit H input cap (q₀+q₁*3) L).andThenLin post).run w =
      ((A.runWith (oracle sp) input {}).map obs).map (postG (U := U)) := by
  let orc := oracleW sp (fun _ => sp.setup)
  have simulated := Machine.run_inlineOracleInitP A H input orc enc inv cap q₀ q₁ L
    handled fits (w,{}) init w encoding
  rw [Machine.run_andThenLin,simulated,PMF.bind_map]
  let prog := A.machine.runOracle A.time input
  have lift := ProbOracleComp.runWith_map_state (oracle sp) orc (fun s => (w,s))
    (fun q s => rfl) prog ({} : GState U σ)
  change ((A.runWith (oracle sp) input {}).map (fun r => (r.1,(w,r.2)))) = A.runWith orc input (w,{}) at lift
  rw [← lift,PMF.bind_map,PMF.map_comp,← PMF.bind_pure_comp]
  apply PMF.bind_congr_on_support
  intro r hr
  have hr' : (r.1,(w,r.2)) ∈ (A.runWith orc input (w,{})).support := by
    rw [← lift,PMF.mem_support_map_iff]
    exact ⟨r,hr,rfl⟩
  obtain ⟨length,h⟩ := A.runWith_support_inv orc inv
    (fun o b s hb hs v hv => (handled.inv o b s hb hs v hv).1) input _ init _ hr'
  exact finish _ _ length h

variable (S t : ℕ) (hS : 0 < S) (j : Step)
local notation "n" => (t+1)
local notation "univ" => Growing.univ S hS n
local notation "cd" => selectedCodes S t hS
local notation "W" => rowBits S n j
local notation "K" => predicateBound S n
local notation "E" => stateBound cd W
local notation "L" => Decryption.inputBound S n hS
local notation "pw" => PE.paramsWord univ (linearUseParams n)
local notation "sample" => Rows S n j × Rows S n j

/-- Only the proofs in the component record use a reference instance. The compiled
code runs on the tagged rows in the input tape. -/
private noncomputable def reference : sample := (fun _ => 0,fun _ => 0)

noncomputable def rowMachine (A : Machine 3) : Machine :=
  let ref := reference S t j
  let hs := handlersP cd (rowComponents S t hS j ref) K [] W
  let cb := rowBounds S t hS j ref
  (A.inlineOracleInit hs pw E (handlerQ0 cb [] + handlerQ1 cd K [] * 3) L).andThenLin
    (Post A.time E (8*n) 1)

private theorem sameBudget (v z : sample) :
    handlerQ0 (rowBounds S t hS j v) [] = handlerQ0 (rowBounds S t hS j z) [] := by
  dsimp only [handlerQ0,glueMP,compTimeP,rowBounds,rowComponents,selectedComps]

theorem rowMachine_law (A : Machine 3) (z : sample) :
    (rowMachine S t hS j A).run (rowWord S n j z) =
      (rowObservations hS t A j z).map (postG (U := univ)) := by
  let ref := reference S t j
  let w := rowWord S n j z
  let sp := selectedOracle S t hS j z
  let orc := oracleW sp (fun _ => selectRows S t j z)
  let idx := parameterIndex S n
  let ringS := ringAt idx n
  let cols := Fin (columns idx)
  let trap := TrapCol (digits idx)
  let secret := (MPK ringS cols trap × Ciphertext ringS cols trap) × KeyWitness S t
  let I := InvS (U := univ) (Sig := secret) (· = w) W (fun _ => True)
  let st := (w,({} : GState univ secret))
  let hs := handlersP cd (rowComponents S t hS j ref) K [] W
  let cb := rowBounds S t hS j z
  have handled := selected_handles S t hS j _ (rowSelector_wf S t j) (rowSelector_law S t j) ref z A cb
  rw [← sameBudget S t hS j ref z] at handled
  have init : I st := ⟨rfl,(rowWord_length S n j z).le,by simp [st,w,rowWord],Or.inl rfl⟩
  apply Eq.trans _ (selected_row_post S t hS A j z)
  exact runRowOracle sp A hs w pw (cd).encState I E _ _ L _ init rfl
    (fun _ h => length_encState_le h) handled fun o state length inv =>
      selected_post_law S t hS j _ o state length ⟨⟨z,inv.1.symm⟩,inv.2⟩

/-- The overhead of the actual three handlers, input initialization and postprocessing
is independent of the oracle adversary and the final distinguisher. -/
noncomputable def rowFactor : ℕ :=
  let ref := reference S t j
  let hs := handlersP cd (rowComponents S t hS j ref) K [] W
  let cb := rowBounds S t hS j ref
  let q := handlerQ0 cb [] + handlerQ1 cd K [] * 3
  initFactor hs q L (pw).length E * (11+498960*(Post 0 E (8*n) 1).descLen) +
    (postA E (8*n) 1+postB E (8*n) 1)+10

/-- States and query budget of the compiled row handlers. -/
noncomputable abbrev rowHandlers :=
  handlersP cd (rowComponents S t hS j (reference S t j)) K [] W

noncomputable abbrev queryBudget :=
  handlerQ0 (rowBounds S t hS j (reference S t j)) [] + handlerQ1 cd K [] * 3

/-- The selection and key programs are the only unbounded components whose state
counts need to be supplied separately. The compiled wrappers add polynomial glue. -/
theorem rowHandler_states {a b : ℕ}
    (setup : PolyCost (fun t => (rowSelector S t j).size) a)
    (key : PolyCost (fun t => (selectedKeyProgram S t).size) b) :
    ∃ d, ∀ o, PolyCost (fun t => (rowHandlers S t hS j o).states) d := by
  let k := PolyCost.const
  have idx : PolyCost (fun t : ℕ => t+1) 1 := PolyCost.index.succIndex
  have attr := (k 8).mul idx
  let gates := (k 5).add (idx.mul (k (S*1020)))
  have cutoff : PolyCost (fun t => predicateBound S (t+1)) 2 :=
    gates.mul (((k 2).mul (attr.add gates)).add (k 2))
  let codes t := selectedCodes S t hS
  let cut t := predicateBound S (t+1)
  have glue : PolyCost (fun t => glueSize (codes t) (cut t) []) 2 :=
    ((((k 1530).add ((k 864).mul attr)).add (k (468*1))).add ((k 264).mul cutoff)).add (k (60*0))
  have pub := projection_size (field_degrees S hS).1.succIndex
  have auth := (Authorization.resources S).2.succIndex
  have chal := selected_challenge_size S hS
  let total := glue.add ((k 2).mul ((((setup.add pub).add key).add auth).add chal))
  refine ⟨_,fun o => total.mono fun t => ?_⟩
  rw [rowHandlers,states_handlersP]
  exact size_handlerProgP_le ..

noncomputable abbrev selectorInput := io2 (R := 632) E (cd).nA 0
noncomputable abbrev keyInput := io2 (R := 632) (sigBound cd W) K 0

private theorem stage_two_input {p : ℕ → XProg 634} {x y : ℕ → ℕ} {u v : ℕ}
    (stage : RowStage 20 634 p) (hx : PolyCost x u) (hy : PolyCost y v) :
    ∃ a b d, PolyCost (fun t => (p t).size) a ∧
      PolyCost (fun t => (p t).timeBoundT (io2 (x t) (y t) 0)) b ∧
      PolyCost (fun t => (p t).lenBoundT (io2 (x t) (y t) 0) 0) d := by
  obtain ⟨a,sz⟩ := stage.size
  obtain ⟨M,T,d,b,hm,ht,_,run⟩ := stage.run (hx.max hy)
  have fits (t) : io2 (R := 632) (x t) (y t) 0 ≤ XProg.zv 20 (max (x t) (y t)) := by
    intro i
    simp only [io2,XProg.zv]
    split_ifs <;> omega
  exact ⟨a,b,d,sz,ht.mono fun t => (run t _ (fits t)).1,
    hm.mono fun t => ((run t _ (fits t)).2 0).trans (XProg.zv_le ..)⟩

/-- Size, clock and output width of row selection on the actual handler input. -/
theorem selector_input_resources :
    ∃ a b d, PolyCost (fun t => (rowSelector S t j).size) a ∧
      PolyCost (fun t => (rowSelector S t j).timeBoundT (selectorInput S t hS j)) b ∧
      PolyCost (fun t => (rowSelector S t j).lenBoundT (selectorInput S t hS j) 0) d :=
  stage_two_input (rowSelector_resources S hS j) (selected_state_degree S hS j)
    ((PolyCost.const 8).mul PolyCost.index.succIndex)

/-- The four bounds here refer to the two programs on their actual handler inputs.
They pay for reading the selected public key and for handling malformed queries. -/
theorem queryBudget_poly {a b c d : ℕ}
    (setup : PolyCost (fun t => (rowSelector S t j).timeBoundT (selectorInput S t hS j)) a)
    (secret : PolyCost (fun t => (rowSelector S t j).lenBoundT (selectorInput S t hS j) 0) b)
    (key : PolyCost (fun t => (selectedKeyProgram S t).timeBoundT (keyInput S t hS j)) c)
    (answer : PolyCost (fun t => (selectedKeyProgram S t).lenBoundT (keyInput S t hS j) 0) d) :
    ∃ e, PolyCost (fun t => queryBudget S t hS j) e := by
  let k := PolyCost.const
  have idx : PolyCost (fun t : ℕ => t+1) 1 := PolyCost.index.succIndex
  have attr := (k 8).mul idx
  let gates := (k 5).add (idx.mul (k (S*1020)))
  have cutoff : PolyCost (fun t => predicateBound S (t+1)) 2 :=
    gates.mul (((k 2).mul (attr.add gates)).add (k 2))
  let codes t := selectedCodes S t hS
  let cap t := stateBound (codes t) (rowBits S (t+1) j)
  let sig t := sigBound (codes t) (rowBits S (t+1) j)
  let cut t := predicateBound S (t+1)
  let cb t := rowBounds S t hS j (reference S t j)
  have state := selected_state_degree S hS j
  have sigDeg : PolyCost sig 23 := state.mono fun _ => Nat.sub_le ..
  have pub := (field_degrees S hS).1.succIndex
  have shift := (field_degrees S hS).2.succIndex
  have cutWidth := selected_prefix_degree S hS
  have width := (k 2).mul (((((sigDeg.add (k 1)).add cutWidth).add shift).add shift).add (k 1))
  have ng : PolyCost (fun t => glueNP (codes t) (cut t) []) 2 :=
    ((((((k 10).mul attr).add (k (11*1))).add (k 40)).add ((k 6).mul cutoff)).add (k 0)).add (k 20)
  let mg := ((((((((((k 0).add state).add secret).add pub).add answer).add (k 1)).add width).add attr).add (k 1)).add cutoff).add (k 2)
  let reads := ((k 3).mul pub).add (k 3)
  let readClock := reads.mul (((k 2).mul (secret.add reads)).add (k 5))
  have rtime : PolyCost (fun t => ((rowComponents S t hS j (reference S t j)).pubP).timeBoundT
      (io2 (cb t).Ssig 0 0)) _ := readClock.mono fun t => by
    change (RingBTVW.Prog.liftP _ _).timeBoundT (io2 _ _ 0) ≤ _
    rw [RingBTVW.Prog.timeBoundT_liftP]
    exact (read_public_bounds ..).2
  have atime : PolyCost (fun t => ((rowComponents S t hS j (reference S t j)).authP).timeBoundT
      (io2 (cut t) (codes t).nA 0)) 4 := by
    simp only [rowComponents,selectedComps,RingBTVW.Prog.timeBoundT_liftP]
    exact (Authorization.resources S).1.succIndex
  have ctime : PolyCost (fun t => ((rowComponents S t hS j (reference S t j)).chalP).timeBoundT
      (io2 (sig t) (codes t).nM 0)) 46 := by
    apply (selected_challenge_clock S hS j).mono
    intro t
    change (RingBTVW.Prog.liftP _ _).timeBoundT (io2 _ _ 0) ≤ _
    rw [RingBTVW.Prog.timeBoundT_liftP]
    exact XProg.timeBoundT_mono _ (RingBTVW.Prog.io2_mono (Nat.sub_le ..) le_rfl)
  let pieces := (((setup.add rtime).add key).add atime).add ctime
  let base := ((ng.mul (((k 2).mul (mg.add ng)).add (k 5))).add pieces).add (k 20)
  exact ⟨_,base.add (((k 2).mul ng).mul (k 3))⟩

/-- Compiling the handlers and postprocessor preserves polynomial dependence on the
scheme size. Only the three handler tables and the common query clock enter as inputs. -/
theorem rowFactor_poly {s q : ℕ}
    (states : ∀ o, PolyCost (fun t => (rowHandlers S t hS j o).states) s)
    (clock : PolyCost (fun t => queryBudget S t hS j) q) :
    ∃ d, PolyCost (fun t => rowFactor S t hS j) d := by
  let Z t := 1 + ∑ o, (9 + (rowHandlers S t hS j o).states)
  have z : PolyCost Z s := by
    simp only [Z,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
    with_reducible
      apply PolyCost.weaken
      · repeat' first | exact states _ | exact PolyCost.const _ | apply PolyCost.add
      · simp
  have desc : PolyCost (fun t => linDescFactor (rowHandlers S t hS j)) (s+s) := by
    change PolyCost (fun t => _ * (Z t + 4) * (_ + Nat.size (Z t))) _
    exact ((PolyCost.const _).mul (z.add (PolyCost.const 4))).mul ((PolyCost.const _).add z.size) |>.weaken (by simp)
  let word t := (PE.paramsWord (Growing.univ S hS (t+1)) (linearUseParams (t+1))).length
  have wordLen (t : ℕ) : word t = 4*(t+1)+3 := by
    simp only [word,PE.paramsWord,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,
      List.length_append,Tape.Prog.length_frame,List.length_nil,List.length_replicate]
    change 2*(t+1)+1+(2*(t+1)+1+(2*0+1+0)) = _
    omega
  have w : PolyCost word 1 := by
    simp only [show word = fun t => 4*(t+1)+3 from funext wordLen]
    exact ((PolyCost.const 4).mul PolyCost.index.succIndex).add (PolyCost.const 3)
  have fixW := (w.add (PolyCost.const 2)).mul ((w.add (PolyCost.const 2)).size.add (PolyCost.const 1))
  let cap t := stateBound (selectedCodes S t hS) (rowBits S (t+1) j)
  have capDeg := selected_state_degree S hS j
  let attr (t : ℕ) := 8*(t+1)
  have attrDeg : PolyCost attr 1 := (PolyCost.const 8).mul PolyCost.index.succIndex
  have post := post_coefficients (by decide : 1 ≤ 23) capDeg attrDeg
  have table : PolyCost (fun t => (Post 0 (cap t) (attr t) 1).descLen) 46 :=
    post.mono fun t => (Nat.le_add_left ..).trans (Nat.le_add_left ..)
  have time : PolyCost (fun t => postA (cap t) (attr t) 1 + postB (cap t) (attr t) 1) 46 :=
    post.mono fun t => Nat.add_le_add_left (Nat.le_add_right ..) _
  have input := (Decryption.input_degree S hS).succIndex
  let init := ((((PolyCost.const 10).mul desc).mul fixW).add
    (((clock.add ((PolyCost.const 2).mul input)).add (PolyCost.const (4*3))).add (PolyCost.const 17))).add
    ((PolyCost.const 4).mul capDeg)
  exact ⟨_,(((init.add (PolyCost.const 21)).mul ((PolyCost.const 11).add
    ((PolyCost.const 498960).mul table))).add time).add (PolyCost.const 10)⟩

theorem rowMachine_cost (A : Machine 3) :
    (rowMachine S t hS j A).cost ≤ rowFactor S t hS j*A.cost := by
  let ref := reference S t j
  let hs := handlersP cd (rowComponents S t hS j ref) K [] W
  let cb := rowBounds S t hS j ref
  let q := handlerQ0 cb [] + handlerQ1 cd K [] * 3
  let M := A.inlineOracleInit hs pw E q L
  let P := Post A.time E (8*n) 1
  let F := initFactor hs q L (pw).length E
  have cost : M.cost ≤ F*A.cost := A.cost_inlineOracleInit_le hs pw E q L
  have clock : M.time ≤ F*A.cost := (Nat.le_add_right ..).trans cost
  have time := Machine.time_andThenLin_le M P
  have desc := Machine.descLen_andThenLin_le M P
  have pt := time_post_le_cost A E (8*n) 1
  have same : P.descLen = (Post 0 E (8*n) 1).descLen := descLen_post ..
  have one := A.one_le_cost
  change (M.andThenLin P).time + (M.andThenLin P).descLen ≤ _
  apply (Nat.add_le_add time desc).trans
  rw [same]
  change _ ≤ (F*(11+498960*(Post 0 E (8*n) 1).descLen) +
    (postA E (8*n) 1+postB E (8*n) 1)+10)*A.cost
  calc
    _ ≤ 11*(F*A.cost)+10*A.cost+(postA E (8*n) 1+postB E (8*n) 1)*A.cost +
        498960*(F*A.cost)*(Post 0 E (8*n) 1).descLen :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ clock)
        (Nat.le_mul_of_pos_right _ one)) pt)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cost))
    _ = _ := by ring

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
