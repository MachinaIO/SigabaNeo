import PE.Impl.RingBTVW.FamilySetupCharge
import PE.Impl.RingBTVW.Prog.EncCostT

/-! An explicit encryption bound using the symbolic per-tape cost of the encryption core. -/

namespace AdvancedEncryption.RingBTVW.Family.Encryption
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.Sym
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Algo

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

private theorem column_count (n : ℕ) :
    (Encode.Enum.list (α := Fin (config n).d)).length = columns n :=
  Algo.len_fin _

private theorem config_d (n : ℕ) : (config n).d = columns n := rfl
private theorem config_w (n : ℕ) : (config n).w = floodBits n := rfl

private theorem attr_len (n : ℕ) :
    (Encode.Enum.list (α := (Sdw (N := degree n) (digit_capacity n)).Attr)).length = nA :=
  Algo.len_fin _

private theorem index_len (n : ℕ) :
    (Encode.Enum.list (α := (Sdw (N := degree n) (digit_capacity n)).ctBits.Index)).length =
      2*(2*digits n*(digits n*degree n)) := Prog.len_Index _

private abbrev hk (n : ℕ) := digit_capacity n
private noncomputable abbrev cfg (n : ℕ) := config n

private noncomputable def literalSum (n : ℕ) := ((tmplList (hk n) (cfg n)).map Prod.snd).sum

private noncomputable def workspace (n : ℕ) :=
  nInE (hk n) (cfg n) + literalSum n + modulusBits n + floodBits n +
    nE (N := degree n) (hk n) + nR (hk n) (cfg n) + columns n * degree n +
    2 * digits n * degree n + degree n * modulusBits n + degree n + 1

private theorem floodDegree : PolyCost floodBits 1 := (PolyCost.const 768).mul scaleUpper

private theorem floodMinDegree : PolyCost (fun n => min (floodBits n) (modulusBits n)) 1 :=
  floodDegree.mono (fun _ => min_le_left ..)

local macro "enc_degree" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible exact PolyCost.const _
  | with_reducible exact ringUpper
  | with_reducible exact widthUpper
  | with_reducible exact digitsUpper
  | with_reducible exact columnsUpper
  | with_reducible exact floodMinDegree
  | with_reducible exact floodDegree
  | with_reducible apply literal_program_degree
  | with_reducible apply PolyCost.add
  | with_reducible apply PolyCost.mul
  | with_reducible apply PolyCost.sub
  | with_reducible apply PolyCost.pow)

private theorem inputDegree : PolyCost (fun n => nInE (hk n) (cfg n)) 16 := by
  simp only [nInE, Encode.Enum.length_prod, Algo.len_fin, Prog.len_trap,
    attr_len, index_len]
  simp only [config_d]
  apply PolyCost.weaken
  · enc_degree
  · decide

private theorem templateDegree : PolyCost literalSum 16 := by
  unfold literalSum
  simp only [tmplList, ctLen, nJenc_eqA, nTrap_eqA, config_d, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  apply PolyCost.weaken
  · enc_degree
  · decide

private theorem spaceDegree : PolyCost workspace 16 := by
  unfold workspace
  simp only [nR_eq,nE_eq,config_d]
  have hin := inputDegree
  have ht := templateDegree
  apply PolyCost.weaken
  · enc_degree
  · decide

private noncomputable def one (n : ℕ) := (Encode.Enum.list (α := Fin 1)).length *
    ((Encode.Enum.list (α := Fin (cfg n).d)).length * (degree n*modulusBits n))
private noncomputable def two (n : ℕ) := (Encode.Enum.list (α := Fin 1)).length *
    ((Encode.Enum.list (α := TrapCol (digits n))).length * (degree n*modulusBits n))
private noncomputable def three (n : ℕ) :=
  (Encode.Enum.list (α := (Sdw (N := degree n) (hk n)).Attr × (Sdw (N := degree n) (hk n)).ctBits.Index)).length *
    ((Encode.Enum.list (α := Fin 1)).length *
      ((Encode.Enum.list (α := RingBTVW.Fresh.Col (digits n))).length * (degree n*modulusBits n)))
private def four (n : ℕ) := degree n*modulusBits n
private noncomputable def parsed (n : ℕ) := parseEGv (one n) (two n) (three n) (four n) (workspace n)
private noncomputable def parsing (n : ℕ) := parseETv (2*RingBTVW.pw.length+1)
    (one n) (two n) (three n) (four n) (workspace n)

private theorem parsedDegree : PolyCost parsed 16 := by
  unfold parsed parseEGv one two three four
  simp only [Encode.Enum.length_prod, Algo.len_fin, Prog.len_trap,
    attr_len,index_len]
  try simp only [config_d]
  have h := spaceDegree
  apply PolyCost.weaken
  · enc_degree
  · decide

private theorem parsingDegree : PolyCost parsing 32 := by
  unfold parsing parseETv ufCTT dropCT forT loopT ufTb one two three four
  simp only [Encode.Enum.length_prod, Algo.len_fin, Prog.len_trap,
    attr_len,index_len]
  try simp only [config_d]
  have h := spaceDegree
  apply PolyCost.weaken
  · enc_degree
  · decide

private noncomputable abbrev sampling (n : ℕ) := encST (hk n) (cfg n) (sampler n).B (parsed n)
private noncomputable abbrev sampled (n : ℕ) := encS (hk n) (cfg n) (sampler n).B (parsed n)

private theorem sampledDegree : PolyCost sampled 16 := by
  change PolyCost (fun n => encS (hk n) (cfg n) (sampler n).B (parsed n)) 16
  simp only [encS_eq,encSN,sampler_width,sampler_scratch,(bEntB_as ..).1,(bEntB_as ..).2,
    (bEntF_as ..).1,(bEntF_as ..).2,nR_eq,nE_eq,Algo.len_fin,Algo.len_col]
  simp only [config_d,config_w]
  have h := parsedDegree
  apply PolyCost.weaken
  · enc_degree
  · decide

private theorem samplingDegree : PolyCost sampling 38 := by
  apply PolyCost.mono _ (fun n => encST_le _ _ (sampler_linear n)
    (lin_bEntB _ _) (lin_bEntF _ _) (parsed n))
  simp only [encSTL,linX,linC,samplerFactor,sampler_width,sampler_scratch,
    (bEntB_as ..).1,(bEntB_as ..).2,(bEntF_as ..).1,(bEntF_as ..).2,nR_eq,nE_eq,
    Algo.len_fin,Algo.len_col]
  simp only [config_d,config_w]
  have h := parsedDegree
  apply PolyCost.weaken
  · enc_degree
  · decide

private theorem coreDegree : PolyCost (fun n => pEval (ρE (hk n) (cfg n) (sampled n)) wE) 22 := by
  simp only [ρE,wE,nTrap_eqA,nJenc_eqA,config_d,pEval,mEval,List.headD_cons,List.tail_cons,
    pow_zero,pow_one,one_mul,mul_one,add_zero]
  apply PolyCost.weaken
  · enc_degree
  · decide

private noncomputable def encBudget (n : ℕ) := parsing n + (sampling n +
    (natLT (tmplList (hk n) (cfg n)) (sampled n) +
      ((2 * sampled n + 3) * pEval (ρE (hk n) (cfg n) (sampled n)) wE + appT (sampled n))))

private theorem budgetDegree : PolyCost encBudget 38 := by
  have templates : PolyCost (fun n => natLT (tmplList (hk n) (cfg n)) (sampled n)) 32 := by
    apply PolyCost.mono _ (fun n => natLT_le _ (sampled n) (literalSum n) (fun p hp =>
      List.le_sum_of_mem (List.mem_map_of_mem hp)))
    have len n : (tmplList (hk n) (cfg n)).length = 27 := rfl
    simp only [len]
    have h := sampledDegree
    have t := templateDegree
    apply PolyCost.weaken
    · enc_degree
    · decide
  have h₁ := parsingDegree
  have h₂ := samplingDegree
  have h₃ := sampledDegree
  have h₄ := coreDegree
  unfold encBudget appT forT loopT stepT
  apply PolyCost.weaken
  · enc_degree
  · decide

private theorem enc_program_budget (n : ℕ) :
    UB (encP (hk n) (cfg n) (sampler n)) (workspace n) (encBudget n) (4*sampled n+1) := by
  have hi : nInE (hk n) (cfg n) ≤ workspace n := by unfold workspace; omega
  have hp : workspace n ≤ parsed n := by unfold parsed parseEGv; omega
  have hp' : parsed n ≤ sampled n := by simp only [sampled,encS]; omega
  have ht := sampler_threshold n
  have hn (p) (h : p ∈ tmplList (hk n) (cfg n)) : p.2 ≤ literalSum n :=
    List.le_sum_of_mem (List.mem_map_of_mem h)
  apply ub_encPT _ _ _ (sampler n).pres6 (P := parsed n) (T := parsing n)
  all_goals first
    | intro p h; exact (hn p h).trans (le_trans (by unfold workspace; omega) (hp.trans hp'))
    | unfold nInE at hi; omega
    | rfl
    | simp only [bCoins,Bnd.count,bEntB,Bnd.seq,bZeros,bCoin,Bnd.prim,bEntF,Algo.len_fin,
        Algo.len_col,nR_eq,nE_eq] at *
      try simp only [config_d,config_w] at *
      apply le_trans _ hp
      unfold workspace
      simp only [nE_eq,nR_eq]
      try simp only [config_d]
      omega

/-- The clock of the encryption machine with the per-tape sweep bound for its core. -/
theorem enc_clock_degree : PolyCost (fun n => ((machines n).enc).time) 38 := by
  apply PolyCost.mono (g := fun n => (2*nInE (hk n) (cfg n)+2) + encBudget n + (2*(4*sampled n+1)+2))
  · have hi := inputDegree
    have hc := budgetDegree
    have hs := sampledDegree
    apply PolyCost.weaken
    · enc_degree
    · decide
  · intro n
    have h := enc_program_budget n (SigabaNeo.Tape.Prog.inputBound 120 (nInE (hk n) (cfg n))) (by
      intro i
      simp only [SigabaNeo.Tape.Prog.inputBound,Function.update_apply]
      split_ifs <;> unfold workspace <;> omega)
    change (encMP _ _ _).time ≤ _
    rw [time_encMP]
    exact Nat.add_le_add (Nat.add_le_add_left h.1 _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h.2 122)) _)

theorem enc_states_degree : PolyCost (fun n => ((machines n).enc).states) 19 := by
  change PolyCost (fun n => ((encP (digit_capacity n) (config n) (sampler n)).toMachineT 120 122 _).states) 19
  simp only [states_toMachineT, card_state, encP, encParseP, ufChunk, dropChunk, encTail, tmplList,
    natL, entB, entF, coinsF, zerosF, repF, withCount, forN, size_seq, size_frame, size_loop,
    nR_eq, nE_eq, ctLen, nJenc, nTrap, Encode.Enum.length_prod, Algo.len_fin,
    Prog.len_trap, attr_len, index_len]
  simp only [config_d,config_w]
  have samplerBound := sampler_program_degree
  apply PolyCost.weaken
  · enc_degree
  · decide

open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram

theorem public_enc_degree : PolyCost (fun n => ((publicImplementation n).machine .enc).cost) 38 := by
  have internal := Machine.polyCost (M := fun n => (machines n).enc) (k := 124) (a := 38) (b := 19)
    (fun _ => rfl) enc_clock_degree enc_states_degree
  have header : PolyCost (fun n => (PublicHeader.header PUniv (familyParams n)).length) 1 := by
    change PolyCost (fun n => (Turing.MultiTapeTM.frame (paramsWord PUniv (familyParams n))).length) 1
    simp only [Turing.MultiTapeTM.length_frame,Generic.length_familyParamsWord_bp]
    exact ((PolyCost.const 2).mul (((PolyCost.const 4).mul PolyCost.index).add
      (PolyCost.const 3))).add (PolyCost.const 1)
  exact Machine.polyCost_linearHeader (a := 38) (M := fun n => (implementation n).machine .enc)
    (k := 124) (fun _ => rfl) (PublicHeader.header PUniv params) header internal

end AdvancedEncryption.RingBTVW.Family.Encryption
