import PE.RingBTVW.LayerEncryptionBounds
import PE.RingBTVW.LayerEncryptionLower
import PE.RingBTVW.LayerSetupCost
import PE.RingBTVW.Prog.CostConf

namespace AdvancedEncryption.RingBTVW.LayerProgram.Encryption
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.Sym
open SigabaNeo.Encode Family AdvancedEncryption.RingBTVW.Prog PE.BranchingProgram
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def encSTL {N K k : ℕ} (n : ℕ) (hk : 2 ^ K < 2 ^ k) (c : Conf N K k) (a s w E wB EB wF EF M : ℕ) : ℕ :=
  let S1 := M + N * K * 1 + N * K * 0
  let S2 := S1 + (Enum.list (α := Fin c.d)).length * N * a + (Enum.list (α := Fin c.d)).length * N * s
  let S3 := S2 + N * a + N * s
  let S4 := S3 + (Enum.list (α := RingBTVW.Fresh.Col k)).length * N * a +
    (Enum.list (α := RingBTVW.Fresh.Col k)).length * N * s
  let S5 := S4 + (Enum.list (α := RingBTVW.Fresh.Col k)).length * N * a +
    (Enum.list (α := RingBTVW.Fresh.Col k)).length * N * s
  let S6 := S5 + ((8*n)*(2*k)*c.d) * (bEntB N K).a + ((8*n)*(2*k)*c.d) * (bEntB N K).s
  let S7 := S6 + (rowCount (N := N) n hk * (2*k)*N) * (bEntF K c.w).a + (rowCount (N := N) n hk * (2*k)*N) * (bEntF K c.w).s
  linC (N * K) M + (linX a s w E ((Enum.list (α := Fin c.d)).length * N) S1 +
    (linX a s w E N S2 + (linX a s w E ((Enum.list (α := RingBTVW.Fresh.Col k)).length * N) S3 +
    (linX a s w E ((Enum.list (α := RingBTVW.Fresh.Col k)).length * N) S4 +
    (linX (bEntB N K).a (bEntB N K).s wB EB (((8*n)*(2*k)*c.d)) S5 +
    (linX (bEntF K c.w).a (bEntF K c.w).s wF EF ((rowCount (N := N) n hk * (2*k)*N)) S6 + linX a s w E N S7))))))

theorem encST_le {N K k : ℕ} (n : ℕ) (hk : 2 ^ K < 2 ^ k) (c : Conf N K k) {Bχ : Bnd} {w E wB EB wF EF : ℕ}
    (hB : Lin Bχ.T w E) (hEB : Lin (bEntB N K).T wB EB) (hEF : Lin (bEntF K c.w).T wF EF) (M : ℕ) :
    encST n hk c Bχ M ≤ encSTL n hk c Bχ.a Bχ.s w E wB EB wF EF M := by
  unfold encST encSTL
  exact Nat.add_le_add (lin_bCoins _ _ _) (Nat.add_le_add (lin_Bcount hB _ _ _)
    (Nat.add_le_add (lin_Bcount hB _ _ _) (Nat.add_le_add (lin_Bcount hB _ _ _)
      (Nat.add_le_add (lin_Bcount hB _ _ _) (Nat.add_le_add (lin_Bcount hEB _ _ _)
        (Nat.add_le_add (lin_Bcount hEF _ _ _) (lin_Bcount hB _ _ _)))))))

/-- `encS` with the shape of the χ sampler as numbers. -/
def encSN {N K k : ℕ} (n : ℕ) (hk : 2 ^ K < 2 ^ k) (c : Conf N K k) (a s M : ℕ) : ℕ :=
  let S1 := M + N * K * 1 + N * K * 0
  let S2 := S1 + (Enum.list (α := Fin c.d)).length * N * a + (Enum.list (α := Fin c.d)).length * N * s
  let S3 := S2 + N * a + N * s
  let S4 := S3 + (Enum.list (α := RingBTVW.Fresh.Col k)).length * N * a +
    (Enum.list (α := RingBTVW.Fresh.Col k)).length * N * s
  let S5 := S4 + (Enum.list (α := RingBTVW.Fresh.Col k)).length * N * a +
    (Enum.list (α := RingBTVW.Fresh.Col k)).length * N * s
  let S6 := S5 + ((8*n)*(2*k)*c.d) * (bEntB N K).a + ((8*n)*(2*k)*c.d) * (bEntB N K).s
  let S7 := S6 + (rowCount (N := N) n hk * (2*k)*N) * (bEntF K c.w).a + (rowCount (N := N) n hk * (2*k)*N) * (bEntF K c.w).s
  S7 + N * a + N * s

theorem encS_eq {N K k : ℕ} (n : ℕ) (hk : 2 ^ K < 2 ^ k) (c : Conf N K k) (Bχ : Bnd) (M : ℕ) :
    encS n hk c Bχ M = encSN n hk c Bχ.a Bχ.s M := rfl


section
variable (S : ℕ) (hS : 0 < S)
private abbrev m (n : ℕ) := parameterIndex S n
private abbrev hk (n : ℕ) := digit_capacity (m S n)
private noncomputable abbrev cfg (n : ℕ) := config (m S n) (predicateBound S n)
private abbrev coinsSampler (n : ℕ) := sampler (m S n) (predicateBound S n)
private def header (n : ℕ) := PE.paramsWord (Growing.univ S hS n) (linearUseParams n)
private theorem header_length (n : ℕ) : (header S hS n).length = 4*n+3 := by
  simp only [header,PE.paramsWord,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,
    List.length_append,Tape.Prog.length_frame,List.length_nil,List.length_replicate]
  change 2*n+1+(2*n+1+(2*0+1+0)) = _
  omega

private theorem rows (n N K k : ℕ) (h : 2^K < 2^k) :
    rowCount (N := N) n h = 8*n*(2*(2*k*(k*N))) := by
  change (Encode.Enum.list (α := Fin (n*8) × Fin 2 × Fresh.Col k × Fin k × Fin N)).length = _
  simp only [Encode.Enum.length_prod, Algo.len_fin]
  ring
private theorem config_d (n : ℕ) : (cfg S n).d = columns (m S n) := rfl
private theorem config_w (n : ℕ) : (cfg S n).w = floodBits (m S n) := rfl
private noncomputable abbrev input (n : ℕ) := inputLength n (hk S n) (cfg S n) (header S hS n)
private noncomputable abbrev nr (n : ℕ) := (8*n)*(2*digits (m S n))*(cfg S n).d
private noncomputable abbrev ne (n : ℕ) := rowCount (N := degree (m S n)) n (hk S n) * (2*digits (m S n))*degree (m S n)
private noncomputable def literalSum (n : ℕ) := ((templates n (hk S n) (cfg S n)).map Prod.snd).sum
private noncomputable def workspace (n : ℕ) :=
  input S hS n + literalSum S n + modulusBits (m S n) + floodBits (m S n) +
    ne S n + nr S n + columns (m S n)*degree (m S n) + 2*digits (m S n)*degree (m S n) +
    degree (m S n)*modulusBits (m S n) + degree (m S n) + 1

private theorem floodDegree : PolyCost (fun n => floodBits (m S n)) 1 :=
  (PolyCost.const 768).mul (scale_upper S)
private theorem floodMinDegree : PolyCost (fun n => min (floodBits (m S n)) (modulusBits (m S n))) 1 :=
  (floodDegree S).mono (fun _ => min_le_left ..)
private theorem index_degree : PolyCost (fun n : ℕ => n) 1 := PolyCost.index
local macro "enc_degree" : tactic => `(tactic| repeat' first
  | with_reducible exact index_degree
  | with_reducible assumption
  | with_reducible exact PolyCost.const _
  | with_reducible exact ring_upper _
  | with_reducible exact width_upper _
  | with_reducible exact digits_upper _
  | with_reducible exact columns_upper _
  | with_reducible exact floodMinDegree _
  | with_reducible exact floodDegree _
  | with_reducible apply literal_program_degree
  | with_reducible apply PolyCost.add
  | with_reducible apply PolyCost.mul
  | with_reducible apply PolyCost.sub
  | with_reducible apply PolyCost.pow)

private theorem input_eq (n : ℕ) : input S hS n =
    (2*(4*n+3)+1) + ((2*(columns (m S n)*(degree (m S n)*modulusBits (m S n)) +
    ((1+(2*digits (m S n)+2*digits (m S n)))*(degree (m S n)*modulusBits (m S n)) +
    (arrayBits (N := degree (m S n)) n (hk S n) + degree (m S n)*modulusBits (m S n))))+1) +
    ((2*(8*n)+1)+((2*1+1)+0))) := by
  unfold input inputLength
  rw [header_length]
  change _ + (2 * (_ + (_ + (arrayBits (N := degree (m S n)) n (hk S n) + _))) + 1 + _) = _
  simp only [Algo.len_fin, len_trap, one_mul]
  simp only [config_d]

private theorem inputDegree : PolyCost (input S hS) 17 := by
  change PolyCost (fun n => input S hS n) 17
  simp only [input_eq, public_array_length]
  apply PolyCost.weaken
  · enc_degree
  · decide

private theorem templateDegree : PolyCost (literalSum S) 17 := by
  unfold literalSum
  simp only [templates, ciphertextBits, rows, nTrap, len_trap, config_d, List.map_cons, List.map_nil,
    List.sum_cons,List.sum_nil]
  apply PolyCost.weaken
  · enc_degree
  · decide

private theorem spaceDegree : PolyCost (workspace S hS) 17 := by
  unfold workspace
  simp only [nr,ne,rows,config_d]
  have hi := inputDegree S hS
  have ht := templateDegree S
  apply PolyCost.weaken
  · enc_degree
  · decide

private noncomputable def one (n : ℕ) := (Enum.list (α := Fin 1)).length * ((Enum.list (α := Fin (cfg S n).d)).length * (degree (m S n)*modulusBits (m S n)))
private noncomputable def two (n : ℕ) := (Enum.list (α := Fin 1)).length * ((Enum.list (α := TrapCol (digits (m S n)))).length * (degree (m S n)*modulusBits (m S n)))
private noncomputable def three (n : ℕ) := arrayBits (N := degree (m S n)) n (hk S n)
private def four (n : ℕ) := degree (m S n)*modulusBits (m S n)
private noncomputable abbrev parsed (n : ℕ) := parseEGv n (one S n) (two S n) (three S n) (four S n) (workspace S hS n)
private noncomputable abbrev parsing (n : ℕ) := parseETv n (2*(header S hS n).length+1) (one S n) (two S n) (three S n) (four S n) (workspace S hS n)
private noncomputable abbrev sampled (n : ℕ) := encS n (hk S n) (cfg S n) (coinsSampler S n).B (parsed S hS n)
private noncomputable abbrev sampling (n : ℕ) := encST n (hk S n) (cfg S n) (coinsSampler S n).B (parsed S hS n)
private theorem parsedDegree : PolyCost (parsed S hS) 17 := by
  unfold parsed parseEGv one two three four
  simp only [Algo.len_fin,len_trap,public_array_length]
  simp only [config_d]
  have space := spaceDegree S hS
  apply PolyCost.weaken
  · enc_degree
  · decide
private theorem parsingDegree : PolyCost (parsing S hS) 34 := by
  unfold parsing parseETv ufCTT dropCT forT loopT ufTb one two three four
  simp only [Algo.len_fin,len_trap,public_array_length,header_length]
  simp only [config_d]
  have space := spaceDegree S hS
  apply PolyCost.weaken
  · enc_degree
  · decide
private theorem sampledDegree : PolyCost (sampled S hS) 17 := by
  unfold sampled
  simp only [encS_eq,encSN,coinsSampler,sampler_width,sampler_scratch,(bEntB_as ..).1,(bEntB_as ..).2,
    (bEntF_as ..).1,(bEntF_as ..).2,rows,Algo.len_fin,Algo.len_col]
  simp only [config_d,config_w]
  have parse := parsedDegree S hS
  apply PolyCost.weaken
  · enc_degree
  · decide
private theorem samplingDegree : PolyCost (sampling S hS) 40 := by
  apply PolyCost.mono _ (fun n => encST_le n (hk S n) (cfg S n) (sampler_linear (m S n) (predicateBound S n))
    (lin_bEntB _ _) (lin_bEntF _ _) (parsed S hS n))
  simp only [encSTL,linX,linC,samplerFactor,sampler_width,sampler_scratch,
    (bEntB_as ..).1,(bEntB_as ..).2,(bEntF_as ..).1,(bEntF_as ..).2,
    Algo.len_fin,Algo.len_col,rows]
  simp only [config_d,config_w]
  have parse := parsedDegree S hS
  apply PolyCost.weaken
  · enc_degree
  · decide

private theorem coreDegree : PolyCost (fun n => pEval (environment n (hk S n) (cfg S n) (sampled S hS n)) wE) 23 := by
  let env n := environment n (hk S n) (cfg S n) (sampled S hS n)
  have hR : PolyCost (fun n => rowCount (N := degree (m S n)) n (hk S n)) 9 := by
    simp only [rows]
    apply PolyCost.weaken
    · enc_degree
    · decide
  have hT : PolyCost (fun n => nTrap (digits (m S n))) 2 := by
    simp only [nTrap,len_trap]
    apply PolyCost.weaken
    · enc_degree
    · decide
  have envDeg : Degrees env [17,4,2,2,6,2,9,1,2,6] :=
    .cons (sampledDegree S hS) <| .cons (ring_upper S) <| .cons (width_upper S) <|
    .cons (digits_upper S) <| .cons (columns_upper S) <| .cons hT <| .cons hR <|
    .cons ((PolyCost.const 8).mul PolyCost.index) <| .cons ((digits_upper S).sub _) <|
    .cons (((ring_upper S).mul (width_upper S)).sub _) .nil
  rw [← sweep_degree]
  exact envDeg.polyCost wE

private noncomputable def budget (n : ℕ) := parsing S hS n + (sampling S hS n +
    (natLT (templates n (hk S n) (cfg S n)) (sampled S hS n) +
      ((2 * sampled S hS n + 3) * pEval (environment n (hk S n) (cfg S n) (sampled S hS n)) wE +
      appT (sampled S hS n))))

private theorem budgetDegree : PolyCost (budget S hS) 40 := by
  have template : PolyCost (fun n => natLT (templates n (hk S n) (cfg S n)) (sampled S hS n)) 34 := by
    apply PolyCost.mono _ (fun n => natLT_le _ (sampled S hS n) (literalSum S n) (fun p hp =>
      List.le_sum_of_mem (List.mem_map_of_mem hp)))
    have len n : (templates n (hk S n) (cfg S n)).length = 27 := rfl
    simp only [len]
    have h := sampledDegree S hS
    have t := templateDegree S
    apply PolyCost.weaken
    · enc_degree
    · decide
  have h₁ := parsingDegree S hS
  have h₂ := samplingDegree S hS
  have h₃ := sampledDegree S hS
  have h₄ := coreDegree S hS
  unfold budget appT forT loopT stepT
  apply PolyCost.weaken
  · enc_degree
  · decide

private theorem program_budget (n : ℕ) :
    UB (program n (hk S n) (cfg S n) (header S hS n) (coinsSampler S n)) (workspace S hS n)
      (budget S hS n) (4*sampled S hS n+1) := by
  have hi : input S hS n ≤ workspace S hS n := by unfold workspace; omega
  have hp : workspace S hS n ≤ parsed S hS n := by unfold parsed parseEGv; omega
  have hp' : parsed S hS n ≤ sampled S hS n := by simp only [sampled,encS]; omega
  have ht : (coinsSampler S n).B.S₀ ≤ modulusBits (m S n) := sampler_threshold _ _
  have hn (p) (h : p ∈ templates n (hk S n) (cfg S n)) : p.2 ≤ literalSum S n :=
    List.le_sum_of_mem (List.mem_map_of_mem h)
  change 2*(header S hS n).length+1 + ((2*(one S n + (two S n + (three S n + four S n)))+1) +
    ((2*(8*n)+1)+((2*1+1)+0))) ≤ workspace S hS n at hi
  have lits : literalSum S n ≤ workspace S hS n := by unfold workspace; omega
  refine ub_encPT n (hk S n) (cfg S n) (header S hS n) (workspace S hS n)
    (coinsSampler S n).pres6 (P := parsed S hS n) (T := parsing S hS n)
    (by omega) (show one S n ≤ _ by omega) (show two S n ≤ _ by omega)
    (show three S n ≤ _ by omega) (show four S n ≤ _ by omega) (by omega) rfl rfl
    ?_ ?_ ?_ ?_ ?_ ?_ (fun p h => (hn p h).trans (lits.trans (hp.trans hp')))
  all_goals apply le_trans _ hp
  all_goals
    simp only [bCoins,Bnd.count,bEntB,Bnd.seq,bZeros,bCoin,Bnd.prim,bEntF,Algo.len_fin,Algo.len_col]
    unfold workspace nr ne
    simp only [config_d,config_w]
    omega

theorem clock_upper : PolyCost (fun n => (machine S hS n).time) 40 := by
  apply PolyCost.mono (g := fun n => (2*input S hS n+2) + budget S hS n + (2*(4*sampled S hS n+1)+2))
  · have hi := inputDegree S hS
    have hb := budgetDegree S hS
    have hs := sampledDegree S hS
    apply PolyCost.weaken
    · enc_degree
    · decide
  · intro n
    have h := program_budget S hS n (SigabaNeo.Tape.Prog.inputBound 120 (input S hS n)) (by
      intro i
      simp only [SigabaNeo.Tape.Prog.inputBound,Function.update_apply]
      split_ifs <;> unfold workspace <;> omega)
    exact Nat.add_le_add (Nat.add_le_add_left h.1 _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h.2 122)) _)

private theorem states_upper : PolyCost (fun n => (machine S hS n).states) 19 := by
  simp only [machine,states_toMachineT,card_state,program,parseProgram,ufChunk,dropChunk,
    coreAndOutput,templates,natL,entB,entF,coinsF,zerosF,repF,withCount,forN,size_seq,
    size_frame,size_loop,ciphertextBits,rows,nTrap,len_trap,Algo.len_fin,Algo.len_col]
  have cfgd n : (config (parameterIndex S n) (predicateBound S n)).d = columns (parameterIndex S n) := rfl
  have cfgw n : (config (parameterIndex S n) (predicateBound S n)).w = floodBits (parameterIndex S n) := rfl
  have head n : (PE.paramsWord (Growing.univ S hS n) (linearUseParams n)).length = 4*n+3 := header_length S hS n
  simp only [cfgd,cfgw,head]
  have hs := sampler_program_degree S
  apply PolyCost.weaken
  · enc_degree
  · decide

private theorem cost_upper : PolyCost (fun n => (machine S hS n).cost) 40 := by
  have up := Machine.polyCost_bitLength (M := machine S hS) (k := 124) (a := 40) (b := 19)
    (fun _ => rfl) (clock_upper S hS) (states_upper S hS)
  exact up

/-- The compiled indexed encryption machine, including its transition table. -/
theorem cost_tight : TightCost (fun n => (machine S hS n).cost) (.polynomial 40 (by decide)) := by
  have up := cost_upper S hS
  apply TightCost.of_polynomial _ (up.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  have lower : n^40 ≤ (machine S hS n).cost := (clock_lower S n hS).trans (Nat.le_add_right ..)
  rw [one_mul]
  convert (show (n : ℝ)^40 ≤ ((machine S hS n).cost : ℝ) by exact_mod_cast lower) using 1
  norm_num

/-- The exact encryption contribution to the harness: n clocks and one description. -/
theorem charged_cost_tight :
    TightCost (fun n => n*(machine S hS n).time + (machine S hS n).descLen)
      (.polynomial 41 (by decide)) := by
  have hc := ((PolyCost.index.mul (clock_upper S hS)).add (cost_upper S hS)).mono
    (f := fun n => n*(machine S hS n).time + (machine S hS n).descLen)
    (fun n => Nat.add_le_add_left (Nat.le_add_left ..) _)
  apply TightCost.of_polynomial _ (hc.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  have lower : n^41 ≤ n*(machine S hS n).time + (machine S hS n).descLen := by
    rw [show 41 = 40+1 by decide, pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_left n (clock_lower S n hS)).trans (Nat.le_add_right ..)
  rw [one_mul]
  convert (show (n : ℝ)^41 ≤ ((n*(machine S hS n).time + (machine S hS n).descLen : ℕ) : ℝ)
    by exact_mod_cast lower) using 1
  norm_num

end
end AdvancedEncryption.RingBTVW.LayerProgram.Encryption
