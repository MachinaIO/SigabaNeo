import PE.RingBTVW.LayerRowFiveArithmetic

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Lattices
open RingBTVW.Prog Family Fresh PE.BranchingProgram Matrix Cslib

set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace RowGsw

/-- The four variable input words are B₀, c₀, the binary matrices, and the attribute. -/
private def scratch := (List.finRange 120).filter (fun i => !(i.val ∈ [1,39,10,5]))
private def templates (N K k d n : ℕ) (i : Fin 120) : List Bool :=
  if i = 43 then gswW N K k else List.replicate (match i.val with
    | 13 => K | 14 => N | 15 => N*K | 19 => d | 21 => 2*k | 22 => n*8
    | 23 => (2*k)*(N*K) | 24 => 2*(2*k)*(N*K) | 25 => 2*(2*k)*N
    | 34 => (n*8)*(2*(2*k)*(N*K))
    | _ => 0) false

/-- The GSW rows in both real hybrids use the same binary-matrix machine as encryption. -/
def program (N K k d n : ℕ) : Tape.Prog 120 :=
  (setTapes (templates N K k d n) scratch).seq RingBTVW.Prog.psiPh

private def maxWord (N K k d n : ℕ) := K + N + N*K + d + 2*k + n*8 +
  (2*k)*(N*K) + 2*(2*k)*(N*K) + 2*(2*k)*N + (n*8)*(2*(2*k)*(N*K))

private theorem template_width {N K k : ℕ} (hk : 2^K < 2^k) (d n : ℕ) (i : Fin 120) :
    (templates N K k d n i).length ≤ maxWord N K k d n := by
  unfold templates maxWord
  split
  · rw [← gswW_enc hk,len_matEnc2]; omega
  · rw [List.length_replicate]; split <;> omega

/-- The GSW interpreter starts by installing its row templates. Its fixed loop body
preserves a uniform tape capacity for every coefficient and attribute bit. -/
theorem program_resources (S : ℕ) :
    RowBlock 120 (fun t => let m := parameterIndex S (t+1)
      .prog (program (degree m) (modulusBits m) (digits m) (columns m) (t+1))) := by
  let m t := parameterIndex S (t+1)
  let word t := maxWord (degree (m t)) (modulusBits (m t)) (digits (m t)) (columns (m t)) (t+1)
  have hn := (ring_upper S).succIndex
  have hk := (width_upper S).succIndex
  have hd := (digits_upper S).succIndex
  have hc := (columns_upper S).succIndex
  have idx : PolyCost (fun t : ℕ => t+1) 1 := PolyCost.index.succIndex
  have space : PolyCost word 9 := by
    unfold word maxWord
    apply PolyCost.weaken
    · with_reducible poly_cost
    · decide
  have count := ((PolyCost.const scratch.length).mul (space.add (PolyCost.const 1))).add (PolyCost.const 1)
  apply RowBlock.progSeq _ (RowBlock.fixed_noGrow RingBTVW.Prog.psiPh (by rfl))
  apply RowBlock.straight (fun t => setTapes_loopFree ..)
  apply count.mono
  intro t
  exact setTapes_count _ _ (template_width (digit_capacity (m t)) _ _) _

theorem program_wf (N K k d n : ℕ) : (program N K k d n).WF :=
  ⟨setTapes_wf ..,RingBTVW.Prog.wf_encCoreP.2.2.2.2.1⟩

variable {N K k n : ℕ} (hk : 2^K < 2^k) (c : Conf N K k)
local notation "ringS" => paramsAt (N := N) n hk
local notation "cols" => Fin c.d
local notation "rowEnc" => matEnc (N := N) (K := K) (Fin 1) cols

/-- On supported matrices the program leaves the encodings of all 8n Ring-GSW
rows on tape 44 in attribute order. -/
theorem output (hN : 0 < N) (hK : 0 < K) (B₀ c₀ : Matrix (Fin 1) cols (Rg N K))
    (x : Growing.Attribute n) (rm : Input n → Matrix cols (Fresh.Col k) (Rg N K))
    (mem : rm ∈ (lawRmBin (S := ringS) (Wd := cols)).support)
    (s : Store 120) (hb : s 1 = (rowEnc).enc B₀) (hc : s 39 = (rowEnc).enc c₀)
    (hr : s 10 = (Encryption.randomMatrixCodec c n).enc rm) (hx : s 5 = Growing.encAttribute n x) :
    (program N K k c.d n).run s 44 =
      (FixedEnc.fun (α := Input n) (matEnc (N := N) (K := K) (Fin 2) (Fresh.Col k))).enc
        (fun i => gswPK B₀ c₀ * rm i + bitR (R := Rg N K) (inputBits x i) • (ringS).Γ.G) := by
  unfold lawRmBin at mem
  erw [PMF.mem_support_map_iff] at mem
  obtain ⟨rr,_,rfl⟩ := mem
  let a := (setTapes (templates N K k c.d n) scratch).run s
  have atTape (i : Fin 120) : a i = if i.val ∈ [1,39,10,5] then s i else templates N K k c.d n i := by
    simp [a,setTapes_run,scratch]
    split_ifs <;> tauto
  have zero (i : Fin 120) (hi : 52 ≤ i.val) : a i = [] := by
    rw [atTape]
    have iv : i ≠ 43 := by intro e; subst i; contradiction
    simp [templates,iv,show i.val ∉ [1,39,10,5] by simp; omega]
    split <;> first | rfl | omega
  have g : (gswW N K k).length = 2*(2*k)*(N*K) := by rw [← gswW_enc hk,len_matEnc2]
  have physical := run_psiPh (N := N) (K := K) (d := c.d) (L := 2*k) a zero
  simp only [atTape] at physical
  simp [templates,g] at physical
  change RingBTVW.Prog.psiPh.run a 44 = _
  rw [physical]
  simp only [Function.update_of_ne (by decide : (44 : Fin 120) ≠ 10),Function.update_self]
  have alg := Encryption.iStepB_list (n := n) hk hN hK B₀ c₀ rr (inputBits x) (List.finRange (n*8))
    (List.replicate ((n*8)*(2*(2*k)*(N*K))) false) [] []
  simp only [List.append_nil,List.length_finRange] at alg
  rw [hb,hc,hr,hx,flatMap_enc_row,flatMap_enc_row,Encryption.rmTEnc_cols (n := n) hk c,
    Encryption.input_bits_word,alg,List.drop_left' (by simp)]
  change _ = ((List.finRange (n*8)).map _).flatMap _
  rw [List.flatMap_map]

end RowGsw
end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
