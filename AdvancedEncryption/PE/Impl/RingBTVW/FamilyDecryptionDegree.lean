import PE.Impl.RingBTVW.FamilyKeySumDegree
import PE.Impl.RingBTVW.FamilyKeyPhaseDegree
import PE.Impl.RingBTVW.Prog.DecTightGen
import PE.Impl.RingBTVW.FamilyHonestCost
import PE.Impl.RingBTVW.FamilyStreamDegree
import PE.Impl.RingBTVW.FamilyMachineStateDegree

/-! Polynomial upper bounds for the charged decryption machine. -/

namespace AdvancedEncryption.RingBTVW.Family.Decryption

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices
open SigabaNeo.Encode AdvancedEncryption.RingBTVW.Prog
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
open BlockParams
private theorem cfgD (n : ℕ) : (cfg n).d = columns n := rfl

private theorem colDegree : PolyCost (fun n => (Enum.list (α := Fin (cfg n).d)).length) 6 := by
  exact columnsUpper.mono (fun n => le_of_eq (Algo.len_fin ((cfg n).d)))

local macro "degree_tree" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible exact PolyCost.const _
  | with_reducible exact ringUpper
  | with_reducible exact widthUpper
  | with_reducible exact digitsUpper
  | with_reducible exact columnsUpper
  | with_reducible exact colDegree
  | with_reducible apply PolyCost.max
  | with_reducible apply PolyCost.add
  | with_reducible apply PolyCost.mul
  | with_reducible apply PolyCost.sub
  | with_reducible apply PolyCost.pow)

local macro "block_degree" : tactic => `(tactic| (
  simp only [lenPK, lenKA, lenCj, lenT, lenZ, lPsi, nJ, offBk, offWk, fixLen, fencLen, rowL,
    Enum.length_prod, Prog.len_fin, Prog.len_trap, Prog.len_col, Prog.len_Attr, Prog.len_Index,
    Prog.len_JC, Prog.len_AI, preTmpl, preTmplC, postTmpl, postTmplC, tmplMax, Prod.snd]
  try simp only [cfgD]
  apply PolyCost.weaken
  · degree_tree
  · decide))

private theorem budget_degree {a : ℕ → ℕ} (ha : PolyCost a 22) :
    PolyCost (fun n => decBudget n (a n)) 22 := by
  unfold decBudget
  block_degree

/-- Postprocessing after the stream, using the exact width of its matrix result. -/
private noncomputable def postClock (n D T : ℕ) :=
  postCT' (lenPK (cap n) (cfg n)) (lenKA (cap n) (cfg n)) (degree n * modulusBits n)
    (offWk (cap n) (cfg n)) (nJ (N := degree n) (cap n) *
      (lenZ (cfg n) + rowL (degree n) (modulusBits n) (digits n)))
    (lenZ (cfg n)) (degree n) (modulusBits n) (digits n) (lenZ (cfg n))
    (rowL (degree n) (modulusBits n) (digits n)) (nJ (N := degree n) (cap n)) D T

theorem post_clock_degree {D T : ℕ → ℕ} (hD : PolyCost D 22) (hT : PolyCost T 22) :
    PolyCost (fun n => postClock n (D n) (T n)) 52 := by
  simp only [postClock,postCT',gadCT',getT,prefT,skT]
  block_degree

/-- Preparation before the stream distinguishes the field width from the number of fields. -/
private noncomputable def preClock (n B : ℕ) :=
  preTCv B B B (((cfg n).d-2)*rowL (degree n) (modulusBits n) (digits n) +
    2*rowL (degree n) (modulusBits n) (digits n)) (nJ (N := degree n) (cap n))
    (lenZ (cfg n) + rowL (degree n) (modulusBits n) (digits n))

theorem pre_clock_degree {B : ℕ → ℕ} (hB : PolyCost B 22) :
    PolyCost (fun n => preClock n (B n)) 52 := by
  simp only [preClock,preTCv,wTv,getT,prefT]
  block_degree

private theorem maxSame {d : ℕ} {f g : ℕ → ℕ} (h : PolyCost f d) (k : PolyCost g d) :
    PolyCost (fun n => max (f n) (g n)) d := by
  simpa only [Nat.max_self] using h.max k

private noncomputable def matrixWidth (n : ℕ) :=
  columns n * (2*digits n) * (degree n*modulusBits n)

private noncomputable def templateBudget (n m : ℕ) := decBudget n m + degree n +
  modulusBits n + digits n + (2*digits n*(degree n*modulusBits n)) +
  (1*(2*digits n)*degree n) + nA + nJ (N := degree n) (cap n) +
  (cfg n).d*(degree n*modulusBits n) + ((cfg n).d-2)*rowL (degree n) (modulusBits n) (digits n) +
  2*rowL (degree n) (modulusBits n) (digits n) + matrixWidth n

private theorem template_budget_degree {m : ℕ → ℕ} (hm : PolyCost m 22) :
    PolyCost (fun n => templateBudget n (m n)) 22 := by
  have hb := budget_degree hm
  unfold templateBudget matrixWidth
  block_degree

private noncomputable def blockOut0 (n : ℕ) :=
  lenPK (cap n) (cfg n) + lenKA (cap n) (cfg n) +
    nJ (N := degree n) (cap n) * rowL (degree n) (modulusBits n) (digits n) + degree n * modulusBits n

private noncomputable def blockOut2 (n : ℕ) := (1*(2*digits n)*degree n)*modulusBits n

attribute [local irreducible] PolyCost in
/-- The decryption block has the same upper degree as the two-input stream at degree 52. -/
theorem block_of_stream (hs : KeyCost.StreamCharge 52) (m : ℕ → ℕ) (hm : PolyCost m 22) :
    ∃ t : ℕ → ℕ, PolyCost t 52 ∧ ∀ n, Ph (cfX (cap n) (cfg n) (stream n))
      (fun _ => m n) (t n) (cfOut (blockOut0 n) (blockOut2 n)) := by
  let B n := templateBudget n (m n)
  have hb : PolyCost B 22 := template_budget_degree hm
  obtain ⟨tw,g,ht,hg,hw⟩ := hs B m hb hm
  let D n := max (g n) (B n)
  have hd : PolyCost D 22 := maxSame (f := g) (g := B) hg hb
  have hp := pre_clock_degree (B := B) hb
  have hq := post_clock_degree (D := D) (T := B) hd hb
  refine ⟨fun n => 256*(2*(m n+1)+3)+(2*(m n+1)+3)+
    (mvBitT (m n) (m n)+(preClock n (B n)+(tw n+postClock n (D n) (B n)))), ?_, ?_⟩
  · unfold mvBitT
    apply PolyCost.weaken
    · degree_tree
    · decide
  intro n l hl
  have pre := ph_preC' (hk := cap n) (c := cfg n) (m n+1) (m n) (B n) (B n) (B n)
    (by unfold B templateBudget decBudget; omega)
  have hpre := pre (by unfold B templateBudget decBudget; omega)
    (by unfold B templateBudget decBudget; omega) (by unfold B templateBudget decBudget; omega)
    (by unfold B templateBudget decBudget; omega) (by unfold B templateBudget decBudget; omega)
    (by unfold B templateBudget decBudget; omega) (by unfold B templateBudget decBudget; omega)
    (by unfold B templateBudget decBudget; omega) le_rfl (by unfold B templateBudget decBudget; omega)
    (by unfold B templateBudget; omega) (by unfold B templateBudget; omega)
    (by unfold B templateBudget; omega) (by unfold B templateBudget; omega)
    (by unfold B templateBudget; omega) (by unfold B templateBudget decBudget; omega)
    (by unfold B templateBudget decBudget; omega) (by unfold B templateBudget; omega)
  have rowpos : 2 ≤ columns n := by
    unfold columns; exact (show 2^1 ≤ 2^(65+6*roundLog n) by apply Nat.pow_le_pow_right <;> omega)
  have hz : rowL (degree n) (modulusBits n) (digits n) ≤ lenZ (cfg n) := by
    change _ ≤ (columns n-1)*_
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hgB : matrixWidth n ≤ B n := by unfold B templateBudget; omega
  have post := ph_postC_bounds (hk := cap n) (c := cfg n) (D n) (matrixWidth n) (B n)
    (le_max_right ..) (hgB.trans (le_max_right ..)) (Register.stream_width_split n).le hz
    (by unfold B templateBudget; omega) (by unfold B templateBudget; omega)
    (by unfold B templateBudget decBudget; omega) (by unfold B templateBudget; omega)
    (by unfold B templateBudget; omega) (by unfold B templateBudget; omega)
    (by unfold B templateBudget decBudget; omega) (by unfold B templateBudget; omega)
    (by unfold B templateBudget decBudget; omega)
  have streamPhase : Ph (stream n) (wfIn (B n) (m n)) (tw n) (cfOut (D n) (matrixWidth n)) :=
    fun z hz => ⟨((stream n).timeBoundT_mono hz).trans (hw n).1,
      Register.stream_layout n z (D n)
        ((((stream n).lenBoundT_mono hz 0).trans ((hw n).2 0)).trans (le_max_left ..))⟩
  apply ph_cfX' hpre (streamPhase.mono (AdvancedEncryption.RingBTVW.Prog.io2_mono (by unfold B templateBudget decBudget; omega) le_rfl)
    le_rfl le_rfl) post (hl 0) (hl 1) hl l le_rfl

private abbrev Bounded {k : ℕ} (d : ℕ) (p : ℕ → XProg k) :=
  ∀ m : ℕ → ℕ, PolyCost m 22 → ∃ t s : ℕ → ℕ, PolyCost t 352 ∧ PolyCost s d ∧
    ∀ n, Ph (p n) (fun _ => m n) (t n) (fun _ => s n)

private theorem cf_degree :
    Bounded 44 (fun n => cfX (cap n) (cfg n) (stream n)) := by
  intro m hm
  let budget n := decBudget n (m n)
  have hb : PolyCost budget 22 := budget_degree hm
  have combined : PolyCost (fun n => max (budget n) (m n)) 22 := by
    exact maxSame (f := budget) (g := m) hb hm
  have streamBounds := stream_degree (fun n => max (budget n) (m n)) combined
  rcases streamBounds with ⟨tw,g,ht,hg,hw⟩
  let scratch n := max (g n) (budget n)
  have hs : PolyCost scratch 22 := maxSame (f := g) (g := budget) hg hb
  let t n := (256 * (2 * ((m n) + 1) + 3) + (2 * ((m n) + 1) + 3) + (mvBitT (m n) (m n) +
      (preTCX (budget n) + ((tw n) + postCT (lenPK (cap n) (cfg n)) (lenKA (cap n) (cfg n)) ((degree n) * (modulusBits n)) (offWk (cap n) (cfg n))
        (nJ (N := (degree n)) (cap n) * (lenZ (cfg n) + RingBTVW.rowL (degree n) (modulusBits n) (digits n))) (lenZ (cfg n)) (degree n) (modulusBits n) (digits n) (lenZ (cfg n))
        (RingBTVW.rowL (degree n) (modulusBits n) (digits n)) (nJ (N := (degree n)) (cap n)) (scratch n)))))
  let o n := postCG (lenPK (cap n) (cfg n)) (lenKA (cap n) (cfg n)) ((degree n) * (modulusBits n))
        (nJ (N := (degree n)) (cap n) * (lenZ (cfg n) + RingBTVW.rowL (degree n) (modulusBits n) (digits n))) (degree n) (modulusBits n) (digits n) (nJ (N := (degree n)) (cap n))
        (RingBTVW.rowL (degree n) (modulusBits n) (digits n)) (scratch n)
  have clock : PolyCost t 352 := by
    dsimp only [t, mvBitT]
    simp only [postCT,preTCX,wTX,postCG,postTmplC,tmplT,gadCT,getT,prefT,skipT,forT,loopT,Prod.snd]
    block_degree
  have space : PolyCost o 44 := by
    dsimp only [o]
    simp only [postCT,preTCX,wTX,postCG,postTmplC,tmplT,gadCT,getT,prefT,skipT,forT,loopT,Prod.snd]
    block_degree
  refine ⟨t,o,clock,space,fun n l hl => ?_⟩
  have input (i : Fin 256) : wfIn (budget n) (m n) i ≤ max (budget n) (m n) := by
    simp only [wfIn, io2]; split_ifs <;> omega
  have H := hw n _ input
  have post : tmplMax (postTmplC (degree n) (modulusBits n) (digits n) (lenZ (cfg n)) (rowL (degree n) (modulusBits n) (digits n)) (nJ (N := degree n) (cap n))) ≤ budget n := by unfold budget decBudget; omega
  have phase := ph_cfX (hk := cap n) (c := cfg n) (X := budget n) (Lw := budget n)
    (a := m n) (LF := m n) (Tw := tw n) (Gw := scratch n) (Mβ := m n)
    H.1 (fun i => (H.2 i).trans (le_max_left ..))
    (by unfold budget decBudget; omega)
    (by unfold budget decBudget; omega)
    (by unfold budget decBudget; omega)
    (by unfold budget decBudget; omega)
    (by unfold budget decBudget; omega)
    (fun x hx => ((le_tmplMax _ x hx).trans post).trans (le_max_right ..)) (hl 0) (hl 1) hl
  exact phase l le_rfl


open SigabaNeo.Lattices.Algo AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram
open SigabaNeo.Tape.Prog

private theorem cfgL n : (cfg n).L = bpLen := rfl
private theorem radWidth n : (Algo.decRadW (modulusBits n)).length = modulusBits n := length_toBits ..

private theorem nDecDegree : PolyCost (fun n => nDec (cap n) (cfg n)) 22 := by
  simp only [nDec,cfgL,skEnc,keyEnc,wEnc,eEnc,rmTEnc,matTEnc,ctEnc,pkEnc,fixLen,fencLen,lenKA,lenZ,rowL,Enum.length_prod,Prog.len_fin,Prog.len_trap,
    Prog.len_col,Prog.len_Attr,Prog.len_Index,Prog.len_JC,Prog.len_AI]
  try simp only [cfgD]
  apply PolyCost.weaken
  · degree_tree
  · decide

private theorem templateDegree : PolyCost (fun n => tmplMax (decTmpl (cfg n))) 22 := by
  simp only [decTmpl,tmplMax,Prod.snd,cfgD,Algo.nT]
  apply PolyCost.weaken
  · degree_tree
  · decide

private theorem offsDegree : PolyCost (fun n => (decOffs (cap n) (cfg n)).sum) 16 := by
  simp only [decOffs,List.sum_cons,List.sum_nil,Algo.nT,skEnc,keyEnc,wEnc,eEnc,rmTEnc,matTEnc,ctEnc,pkEnc]
  block_degree

private theorem add_constants {f : ℕ → ℕ} (h : PolyCost f 22) (p q : ℕ) :
    PolyCost (fun n => p + (f n + 1) + q) 22 := by
  apply PolyCost.weaken
  · degree_tree
  · decide

private theorem scaled_plus {f : ℕ → ℕ} (h : PolyCost f 22) (p q : ℕ) :
    PolyCost (fun n => p*(f n+q)) 22 := by
  apply PolyCost.weaken
  · degree_tree
  · decide

private theorem front_degree_at (b : ℕ) (hb : b ≤ BpComp.bpLenA) (h49 : b ≤ 2^49)
    {f : ℕ → ℕ} (h : PolyCost f 22) : PolyCost (fun n => frontBTn b b (f n)) 44 := by
  let x n := b + (f n + 1) + 2^64
  have hx := add_constants h b (2^64)
  apply PolyCost.mono (g := fun n => 2^8 * (x n)^2)
  · have pow := PolyCost.pow (f := x) (a := 22) hx 2
    exact PolyCost.mul (f := fun _ => 2^8) (g := fun n => (x n)^2) (a := 0) (b := 44)
      (PolyCost.const _) pow
  · intro n
    apply frontBTn_le hb h49 <;> dsimp only [x] <;> omega

private theorem front_degree {f : ℕ → ℕ} (h : PolyCost f 22) :
    PolyCost (fun n => frontBTn bpLen bpLen (f n)) 44 :=
  front_degree_at bpLen (by decide) bpLen_le h

private noncomputable abbrev blockD n := cfX (cap n) (cfg n) (stream n)
theorem dec_clock_degree :
    PolyCost (fun n => ((machines n).dec).time) 352 := by
  let a n := 16*(nDec (cap n) (cfg n)+2)
  have ha : PolyCost a 22 := scaled_plus nDecDegree 16 2
  have merged : PolyCost (fun n => max (a n) (frontBA bpLen)) 22 :=
    maxSame (f := a) (g := fun _ => frontBA bpLen) ha
      ((PolyCost.const (frontBA bpLen)).weaken (Nat.zero_le 22))
  have inner := cf_degree (fun n => max (a n) (frontBA bpLen)) merged
  rcases inner with ⟨t,g,ht,hg,h⟩
  let s n := max (g n) (tmplMax (decTmpl (cfg n)))
  have hs : PolyCost s 44 := maxSame (f := g) (g := fun n => tmplMax (decTmpl (cfg n))) hg
    (templateDegree.weaken (by decide : 22 ≤ 44))
  let b n := (decOffs (cap n) (cfg n)).sum
  have hb : PolyCost b 16 := offsDegree
  have bound n := ph_decGenF (hk := cap n) (c := cfg n) frEmb_eF (by decide) (frontSpec_frontBP bpLen).ph
    (blockD n) (b n) (Tb := t n) (Gb := s n)
    (fun l _ _ hl l' hl' => ⟨(h n l' (hl'.trans hl)).1,fun i => ((h n l' (hl'.trans hl)).2 i).trans
      (le_max_left ..)⟩) (fun _ hx => List.le_sum_of_mem hx) (fun x hx => (le_tmplMax _ x hx).trans (le_max_right ..))
  apply PolyCost.mono (g := fun n => 2*(nDec (cap n) (cfg n)+1)+2+
    decGTF (cap n) (cfg n) (frontBTn bpLen bpLen (a n)) (frontBA bpLen) (b n) (t n) (s n) +
    (2* decBLF (cap n) (cfg n) (frontBA bpLen) (b n) (s n) + 2))
  · have hf := front_degree ha
    have hi := nDecDegree
    simp only [decGTF,decBLF,decBTF,decFG,decFT,parse4T,longT,putT,leT,unfrT,prefT,
      getT,frT,decTmpl,tmplT,Prod.snd,radWidth,cfgD,Algo.nT]
    apply PolyCost.weaken
    · degree_tree
    · decide
  · intro n
    change (decMachineP _ _ _).time ≤ _
    rw [time_decMachineP]
    exact Nat.add_le_add (Nat.add_le_add_left (bound n).1 _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (bound n).2) _)

attribute [local irreducible] PolyCost in
/-- Per-tape costs of the public front end, the stream block and the final decoder. -/
theorem dec_clock_of_stream (hs : KeyCost.StreamCharge 52) :
    PolyCost (fun n => ((machines n).dec).time) 52 := by
  let a n := 16*(nDec (cap n) (cfg n)+2)
  have ha : PolyCost a 22 := scaled_plus nDecDegree 16 2
  let m n := max (a n) (frontBA bpLen)
  have hm : PolyCost m 22 := maxSame ha ((PolyCost.const _).weaken (Nat.zero_le 22))
  obtain ⟨t,ht,hblock⟩ := block_of_stream hs m hm
  let b n := (decOffs (cap n) (cfg n)).sum
  let T n := modulusBits n + degree n + degree n*modulusBits n + 1 + 2*digits n +
    columns n + Algo.nT (digits n)
  let U n := T n + blockOut0 n + 2*digits n*(degree n*modulusBits n)
  have hb : PolyCost b 16 := offsDegree
  have hT : PolyCost T 8 := by
    unfold T Algo.nT
    apply PolyCost.weaken
    · degree_tree
    · decide
  have hU : PolyCost U 16 := by unfold U blockOut0; block_degree
  have hf := front_degree ha
  have hi := nDecDegree
  have bound n := ph_decGenF' (hk := cap n) (c := cfg n) frEmb_eF (by decide)
    (frontSpec_frontBP bpLen).ph (blockD n) (b n) (U n) (T n) (blockOut0 n) (blockOut2 n)
    (Tb := t n) (fun z _ _ hz => (hblock n).mono hz le_rfl le_rfl)
    (fun _ hx => List.le_sum_of_mem hx) (by unfold U; omega)
    (by unfold blockOut2; simp only [Nat.one_mul,Nat.mul_assoc]; exact le_rfl)
    (by unfold U; omega) (by unfold T; omega) (by unfold T; omega)
    (by unfold T; omega) (by unfold T; omega) (by unfold T; omega)
    (by rw [cfgD]; unfold T; omega) (by unfold T; omega) (by unfold U; omega)
  apply PolyCost.mono (g := fun n => 2*(nDec (cap n) (cfg n)+1)+2+
    decGT' (nDec (cap n) (cfg n)) (frontBTn bpLen bpLen (a n)) (m n) (t n)
      (decFT' (degree n) (modulusBits n) (digits n) (columns n) (Algo.nT (digits n))
        (b n) (U n) (T n)) (decG' (modulusBits n) (b n) (U n)) +
    (2*decBL' (m n) (decG' (modulusBits n) (b n) (U n))+2))
  · simp only [decGT',decBT',decFT',decG',decBL',getT,prefT,wMV,decTailT,putT,parse4T,longT,
      leT,unfrT,frT,Algo.nT,List.length_cons,List.length_nil]
    apply PolyCost.weaken
    · degree_tree
    · decide
  · intro n
    change (decMachineP _ _ _).time ≤ _
    rw [time_decMachineP]
    exact Nat.add_le_add (Nat.add_le_add_left (bound n).1 _)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (bound n).2) _)

private theorem block_states_degree : PolyCost (fun n => (blockD n).size) 22 := by
  apply PolyCost.mono _ (fun n => size_cfX_le (hk := cap n) (c := cfg n) (stream n)
    (X := decBudget n 0) (m := decBudget n 0) (by unfold decBudget; omega) (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)
    (by unfold decBudget; omega)

    (fun x hx => lt_of_le_of_lt ((le_tmplMax _ x hx).trans (by unfold decBudget; omega)) Nat.lt_two_pow_self)
    (fun x hx => lt_of_le_of_lt ((le_tmplMax _ x hx).trans (by unfold decBudget; omega)) Nat.lt_two_pow_self))
  have hb := budget_degree ((PolyCost.const 0).weaken (show 0 ≤ 22 by decide))
  have hs := stream_size_degree
  apply PolyCost.weaken
  · degree_tree
  · decide

private theorem dec_program_degree : PolyCost (fun n => (decGenP (cap n) (cfg n) (blockD n)).size) 22 := by
  have hf : PolyCost (fun n => (frontBP (cfg n).L).size) 0 := PolyCost.const (frontBP bpLen).size
  have hb := block_states_degree
  have ht := templateDegree
  have hi := nDecDegree
  have ho := offsDegree
  apply PolyCost.mono _ (fun n => size_decGenF (cap n) (cfg n) eF (frontBP (cfg n).L) (blockD n) _ _
    (fun x hx => List.le_sum_of_mem hx) (fun x hx => (le_tmplMax _ x hx).trans_lt Nat.lt_two_pow_self))
  apply PolyCost.weaken
  · degree_tree
  · decide

theorem dec_states_degree : PolyCost (fun n => ((machines n).dec).states) 22 := by
  change PolyCost (fun n => ((decGenP (cap n) (cfg n) (blockD n)).toMachineB 255 0
    (nDec (cap n) (cfg n))).states) 22
  simp only [XProg.states_toMachineB, XProg.card_state]
  have hp := dec_program_degree
  have hi := nDecDegree
  apply PolyCost.weaken
  · degree_tree
  · decide

/-- The public decryption clock and its compiled table, including parameter translation. -/
theorem public_dec_degree : PolyCost (fun n => ((publicImplementation n).machine .dec).cost) 352 := by
  have internal := Machine.polyCost (M := fun n => (machines n).dec) (k := 256) (a := 352) (b := 22)
    (fun _ => rfl) dec_clock_degree dec_states_degree
  have header : PolyCost (fun n => (PublicHeader.header PUniv (familyParams n)).length) 1 := by
    change PolyCost (fun n => (Turing.MultiTapeTM.frame (paramsWord PUniv (familyParams n))).length) 1
    simp only [Turing.MultiTapeTM.length_frame,Generic.length_familyParamsWord_bp]
    exact ((PolyCost.const 2).mul (((PolyCost.const 4).mul PolyCost.index).add
      (PolyCost.const 3))).add (PolyCost.const 1)
  exact Machine.polyCost_linearHeader (a := 352) (M := fun n => (implementation n).machine .dec)
    (k := 256) (fun _ => rfl) (PublicHeader.header PUniv params) header internal

theorem public_dec_of_stream (hs : KeyCost.StreamCharge 52) : PolyCost (fun n => ((publicImplementation n).machine .dec).cost) 52 := by
  have internal := Machine.polyCost (M := fun n => (machines n).dec) (k := 256) (a := 52) (b := 22)
    (fun _ => rfl) (dec_clock_of_stream hs) dec_states_degree
  have header : PolyCost (fun n => (PublicHeader.header PUniv (familyParams n)).length) 1 := by
    change PolyCost (fun n => (Turing.MultiTapeTM.frame (paramsWord PUniv (familyParams n))).length) 1
    simp only [Turing.MultiTapeTM.length_frame,Generic.length_familyParamsWord_bp]
    exact ((PolyCost.const 2).mul (((PolyCost.const 4).mul PolyCost.index).add
      (PolyCost.const 3))).add (PolyCost.const 1)
  exact Machine.polyCost_linearHeader (a := 52) (M := fun n => (implementation n).machine .dec)
    (k := 256) (fun _ => rfl) (PublicHeader.header PUniv params) header internal

end AdvancedEncryption.RingBTVW.Family.Decryption
