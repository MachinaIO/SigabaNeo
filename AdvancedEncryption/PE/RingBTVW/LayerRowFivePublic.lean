import PE.RingBTVW.LayerRowFiveGsw
import PE.RingBTVW.LayerCipherLoaderCost

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices
open SigabaNeo.Lattices.Algo
open RingBTVW.Prog Family Fresh PE.BranchingProgram Matrix Cslib Cslib.Probability

set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

private def bitsBank : Fin 13 ↪ Fin 634 where
  toFun j := ⟨202+j.val,by omega⟩
  inj' := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega

private def publicBank : Fin 82 ↪ Fin 634 where
  toFun j := ⟨320+j.val,by omega⟩
  inj' := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega

private def resetScratch := setTapes (fun _ : Fin 82 => []) ((List.finRange 82).filter
  (fun j => !(j.val ∈ [0,10])))

variable {N K k : ℕ} (hk : 2^K < 2^k) (c : Conf N K k) (n : ℕ)
local notation "ringS" => paramsAt (N := N) n hk
local notation "I" => Input n × BI N k
local notation "instEnc" => inst5Enc (N := N) (K := K) (k := k) c.d
local notation "instT" => Pub (Fin c.d) (Rg N K) k × Pub (Fin c.d) (Rg N K) k
local notation "row" => matEnc (N := N) (K := K) (Fin 1) (Fin c.d)
local notation "psiT" => Input n → Matrix (Fin 2) (Fresh.Col k) (Rg N K)

private theorem gadgetRows (Ψ : psiT) :
    selW (Enum.list (α := I)).length (2*k*(N*K))
      ((Enum.list (α := I)).map fun j => coeffBool (Ψ j.1) j.2) (gadW N K k) [] =
      (Encryption.errorCodec (N := N) hk n).enc (fun j => bitsOf ringS Ψ j • (ringS).Γ₁.G) := by
  apply (selW_map (Enum.list (α := I)) _ _ _ _).trans
  change _ = (FixedEnc.fun (α := I) (matEnc (N := N) (K := K) (Fin 1) (Fresh.Col k))).enc _
  rw [funEnc_flatMap]
  congr 1
  funext j
  rw [Encryption.bitsOf_eq hk,gadW_eq_matEnc hk]
  exact bitR_smul_word (by rw [Algo.len_fin,len_col]; ring) _ _

/-- Read the public base row and the binary columns from the tagged sample, then
combine the public base with the gadget rows selected by the GSW coefficient bits. -/
def publicFromBits :=
  (frame ⟨vGet 3 0,by decide⟩ (getB 1 (fixLen row))).seq <|
  (frame ⟨vGet 6 0,by decide⟩ (getB (columnOffset c)
    (fixLen (columnsCodec (N := N) c n)))).seq <|
  (frame ⟨vGad 9,by decide⟩ (gadB N K k)).seq <|
  (frame ⟨vSel 11 10 9 19,by decide⟩ (selB (Enum.list (α := I)).length (2*k*(N*K)))).seq
    (hashRows c n)

theorem publicFromBits_wf : (publicFromBits c n).WF :=
  ⟨wf_getB ..,wf_getB ..,wf_gadB ..,wf_selB ..,hashRows_wf ..⟩

theorem publicFromBits_law (i : instT) (r : CoinFields c n) (Ψ : psiT) (s : Store 82)
    (clean : Blank20 s) (zero : s 19 = [])
    (raw : s 0 = (true :: (instEnc).enc i) ++ (coinsCodec hk c n).enc r)
    (bits : s 10 = (Enum.list (α := I)).map fun j => coeffBool (Ψ j.1) j.2) :
    ∃ out, (publicFromBits c n).law s = PMF.pure out ∧ out 12 =
      (Encryption.errorCodec (N := N) hk n).enc (fun j => i.1.1 * wMat (S := ringS) r.2.1 j +
        bitsOf ringS Ψ j • (ringS).Γ₁.G) := by
  have first : takeD (fixLen row) ((s 0).drop 1) = (row).enc i.1.1 := by
    rw [raw]
    change takeD _ ((((row).enc i.1.1 ++ _) ++ _) ++ _) = _
    simp only [List.append_assoc]
    exact takeD_enc_app _ _ _
  have cols := columns_read hk c n i r
  rw [← raw] at cols
  rw [publicFromBits,law_seq,plc_getB' _ _ _ _ _ _ clean rfl first,PMF.pure_bind,
    law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp) cols,PMF.pure_bind,
    law_seq,plc_gadB _ _ _ (by bl20),PMF.pure_bind,
    law_seq,plc_selB' _ _ _ _ _ _ _ _ (by bl20) (by simpa using bits) (by simp)
      (by simpa using zero) (gadgetRows hk n Ψ),PMF.pure_bind,
    hashRows_law hk c n _ (by bl20) r.2.1 i.1.1 (fun j => bitsOf ringS Ψ j • (ringS).Γ₁.G) (by simp) (by simp) (by simp; rfl)]
  exact ⟨_,rfl,by simp⟩

/-- Preserve Ψ, extract its coefficient bits on a fresh bank, then compute every Bⱼ. -/
def publicProgram :=
  (XProg.prog (.prim (.copy 203 126)) : XProg 634).seq <|
  (frame bitsBank (XProg.prog (cipherBitsProgram N K k n))).seq <|
  (XProg.prog (.prim (.copy 320 0))).seq <|
  (XProg.prog (.prim (.copy 330 202))).seq
    (frame publicBank ((XProg.prog resetScratch).seq (publicFromBits c n)))

theorem publicFromBits_resources (S : ℕ) :
    RowBlock 20 (fun t => let m := parameterIndex S (t+1)
      publicFromBits (config m (predicateBound S (t+1))) (t+1)) := by
  have hn := (ring_upper S).succIndex
  have hk := (width_upper S).succIndex
  have hd := (digits_upper S).succIndex
  have hc : PolyCost (fun t => (config (parameterIndex S (t+1)) (predicateBound S (t+1))).d) 6 :=
    (columns_upper S).succIndex
  have idx : PolyCost (fun t : ℕ => t) 1 := PolyCost.index
  simp only [publicFromBits,columnOffset,hashRows,fixLen,BI,Input,Enum.length_prod,Algo.len_fin]
  repeat' first
    | with_reducible apply RowBlock.seq
    | with_reducible apply RowBlock.embed (j := 2) _ (by decide +kernel)
    | with_reducible apply RowBlock.embed (j := 1) _ (by decide +kernel)
    | with_reducible apply RowBlock.embed (j := 4) _ (by decide +kernel)
    | with_reducible apply RowBlock.get | with_reducible apply RowBlock.gadget | with_reducible apply RowBlock.selectBits | with_reducible apply RowBlock.hashRows
    | assumption | with_reducible exact PolyCost.const _ | with_reducible apply PolyCost.add | with_reducible apply PolyCost.mul

theorem publicProgram_resources (S : ℕ) :
    RowBlock 634 (fun t => let m := parameterIndex S (t+1)
      publicProgram (config m (predicateBound S (t+1))) (t+1)) := by
  unfold publicProgram
  apply RowBlock.seq (RowBlock.copy _ _ (by decide))
  apply RowBlock.seq
  · apply RowBlock.embed (j := 13) bitsBank (fun i => iff_of_true (bitsBank i).isLt i.isLt)
    · apply RowBlock.progSeq _ (RowBlock.fixed_noGrow _ Tape.Prog.noGrow_coefBitsP)
      exact RowBlock.straight (fun _ => setTapes_loopFree ..) (BggLoaderCost.bit_initialization_count S).succIndex
  apply RowBlock.seq (RowBlock.copy _ _ (by decide))
  apply RowBlock.seq (RowBlock.copy _ _ (by decide))
  apply RowBlock.embed (j := 82) publicBank (fun i => iff_of_true (publicBank i).isLt i.isLt)
  apply RowBlock.after_clear (j := 20) _ (publicFromBits_resources S)
  intro i h
  simp only [List.mem_filter,List.mem_finRange, true_and]
  simp
  omega

theorem publicProgram_wf : (publicProgram c n).WF :=
  ⟨trivial,(cipherBitsProgram_cert ..).1,trivial,trivial,setTapes_wf ..,publicFromBits_wf ..⟩

theorem publicProgram_law (i : instT) (r : CoinFields c n) (Ψ : psiT) (s : Store 634)
    (raw : s 0 = (true :: (instEnc).enc i) ++ (coinsCodec hk c n).enc r)
    (psi : s 126 = (FixedEnc.fun (α := Input n) (matEnc (N := N) (K := K) (Fin 2) (Fresh.Col k))).enc Ψ) :
    ∃ out, (publicProgram c n).law s = PMF.pure out ∧ out 126 = s 126 ∧ out 12 = s 12 ∧
      out 0 = s 0 ∧ out 332 = (Encryption.errorCodec (N := N) hk n).enc
        (fun j => i.1.1 * wMat (S := ringS) r.2.1 j + bitsOf ringS Ψ j • (ringS).Γ₁.G) ∧
      ∀ j : Fin 634, j.val < 202 → out j = s j := by
  let a := Function.update s 203 (s 126)
  let chunk := (cipherBitsProgram N K k n).run (a ∘ bitsBank)
  let b := embedF bitsBank a chunk
  have bank : (frame bitsBank (XProg.prog (cipherBitsProgram N K k n))).law a = PMF.pure b := by
    rw [law_frame,law_prog,Tape.Prog.law_eq_run_of_coinFree _ (cipherBitsProgram_cert ..).2,PMF.pure_map]
    rfl
  have extracted : b 202 = (Enum.list (α := I)).map fun j => coeffBool (Ψ j.1) j.2 := by
    change embedF bitsBank a chunk (bitsBank 0) = _
    rw [embedF_apply_self]
    apply cipherBitsProgram_fields hk ((Nat.pow_lt_pow_iff_right (by norm_num)).mp hk).le Ψ _ []
    simpa [a,bitsBank] using psi
  have keep (j : Fin 634) (hj : j.val < 202) : b j = s j := by
    change embedF bitsBank a chunk j = _
    rw [outside_frame]
    · exact Function.update_of_ne (by intro e; subst j; contradiction) _ _
    · intro q eq
      have := congrArg Fin.val eq
      dsimp [bitsBank] at this
      omega
  let p := Function.update (Function.update b 320 (b 0)) 330 (b 202)
  let inner := resetScratch.run (p ∘ publicBank)
  have atTape (j : Fin 82) : inner j = if j.val ∈ [0,10] then p (publicBank j) else [] := by
    simp [inner,resetScratch,setTapes_run]
    split_ifs <;> tauto
  have in0 : inner 0 = s 0 := by simp [atTape,p,publicBank,keep 0 (by decide)]
  have in10 : inner 10 = b 202 := by simp [atTape,p,publicBank]
  obtain ⟨o,ho,field⟩ := publicFromBits_law hk c n i r Ψ inner
    (by intro j hj; simp [atTape,show j.val ≠ 0 by omega,show j.val ≠ 10 by omega])
    (by simp [atTape]) (in0.trans raw) (in10.trans extracted)
  have last : (frame publicBank ((XProg.prog resetScratch).seq (publicFromBits c n))).law p =
      PMF.pure (embedF publicBank p o) := by
    rw [law_frame,law_seq,law_prog,Tape.Prog.law_eq_run_of_coinFree _ (show resetScratch.CoinFree from setTapes_det ..),PMF.pure_bind]
    change ((publicFromBits c n).law inner).map _ = _
    rw [ho,PMF.pure_map]
  rw [publicProgram,law_seq,XProg.law_prim,PMF.pure_bind]
  change (frame bitsBank _).law ((Prim.copy 203 126).apply s) = _ at bank
  rw [law_seq,bank,PMF.pure_bind,law_seq,XProg.law_prim,PMF.pure_bind,
    law_seq,XProg.law_prim,PMF.pure_bind]
  simp only [Prim.apply,Function.update_of_ne (by decide : (202 : Fin 634) ≠ 320)]
  rw [last]
  have kept (j : Fin 634) (hj : j.val < 202) : embedF publicBank p o j = s j := by
    rw [outside_frame]
    · have h1 : j ≠ 320 := by intro e; subst j; contradiction
      have h2 : j ≠ 330 := by intro e; subst j; contradiction
      simpa [p,h1,h2] using keep j hj
    · intro q eq
      have := congrArg Fin.val eq
      dsimp [publicBank] at this
      omega
  exact ⟨_,rfl,kept 126 (by decide),kept 12 (by decide),kept 0 (by decide),
    (embedF_apply_self publicBank p o 12).trans field,kept⟩

private def packWitness : Tape.Prog 634 :=
  (setTapes (fun _ => []) [510,511,512]).seq (Tape.Prog.appL 510 511 512 [8,9,16,10,126])

private theorem packWitness_cert : packWitness.WF ∧ packWitness.CoinFree :=
  Tape.Prog.wf_coinFree_seq ⟨setTapes_wf ..,setTapes_det ..⟩
    ⟨Tape.Prog.wf_appL (by decide) (by decide) _,Tape.Prog.coinFree_appL ..⟩

private theorem packWitness_run (s : Store 634) :
    let o := packWitness.run s
    o 510 = s 8 ++ (s 9 ++ (s 16 ++ (s 10 ++ s 126))) ∧
    ∀ j : Fin 634, j.val < 510 → o j = s j := by
  dsimp only
  rw [packWitness,Tape.Prog.run_seq,Tape.Prog.run_appL (by decide) (by decide) (by decide)]
  · simp [setTapes_run]
    intro j hj
    have hq (q : Fin 634) (h : 510 ≤ q.val) : j ≠ q := by intro e; subst j; omega
    simp [hq 510 (by decide),hq 511 (by decide),hq 512 (by decide)]
  all_goals simp [setTapes_run]

def rowProgram := (gswProgram hk c n).seq ((publicProgram c n).seq (.prog packWitness))

theorem rowProgram_resources (S : ℕ) :
    RowStage 20 634 (fun t => let m := parameterIndex S (t+1)
      rowProgram (digit_capacity m) (config m (predicateBound S (t+1))) (t+1)) := by
  apply RowStage.seq (gswProgram_resources S)
  apply RowBlock.seq (publicProgram_resources S)
  apply RowBlock.progSeq (RowBlock.straight (fun _ => setTapes_loopFree ..) (PolyCost.const _))
  exact RowBlock.appendList (by decide) (by decide) (by decide) _ (by decide)

theorem rowProgram_wf : (rowProgram hk c n).WF := ⟨gswProgram_wf ..,publicProgram_wf ..,packWitness_cert.1⟩

section
variable (S t : ℕ)
local notation "a" => t+1
local notation "m" => parameterIndex S (t+1)
local notation "par" => config m (predicateBound S (t+1))
local notation "hbits" => digit_capacity m
local notation "ρ" => Pub (Fin (Conf.d par)) (Rg (degree m) (modulusBits m)) (digits m)

theorem rowProgram_law (i : ρ × ρ) (x : Growing.Attribute a) (r : CoinFields par a)
    (mem : r ∈ (coins hbits par a).support) :
    let raw := (true :: (inst5Enc (N := degree m) (K := modulusBits m) (k := digits m)
      (Conf.d par)).enc i) ++ (coinsCodec hbits par a).enc r
    let z := fiveOutput S t i x r.1 r.2.1 r.2.2.1 r.2.2.2
    ∃ out, (rowProgram hbits par a).law (io2 (R := 632) raw (Growing.encAttribute a x) []) = PMF.pure out ∧
      out 0 = raw ∧ out 9 = (matEnc (N := degree m) (K := modulusBits m) (Fin 1) (Fin (Conf.d par))).enc z.1.2.c₀ ∧
      out 332 = (Encryption.errorCodec (N := degree m) hbits a).enc z.1.1.Bj ∧
      out 126 = (FixedEnc.fun (α := Input a) (matEnc (N := degree m) (K := modulusBits m)
        (Fin 2) (Fresh.Col (digits m)))).enc z.1.2.Ψ ∧
      out 12 = (Encryption.errorCodec (N := degree m) hbits a).enc z.1.2.cj ∧ out 510 = (witnessCodec S t).enc z.2 := by
  intro buf z
  obtain ⟨s,run,raw,attr,c0,rm,w,cj,psi⟩ := gswProgram_law hbits par a (Nat.two_pow_pos _)
    (Nat.two_pow_pos _) i x r mem
  obtain ⟨out,run2,keepPsi,keepCj,_,bj,keep⟩ := publicProgram_law hbits par a i r _ s raw psi
  rw [rowProgram,law_seq,run,PMF.pure_bind,law_seq,run2,PMF.pure_bind,law_prog,
    Tape.Prog.law_eq_run_of_coinFree _ packWitness_cert.2]
  have packed := packWitness_run out
  refine ⟨_,rfl,(packed.2 0 (by decide)).trans ((keep 0 (by decide)).trans raw),
    (packed.2 9 (by decide)).trans ((keep 9 (by decide)).trans c0),
    (packed.2 332 (by decide)).trans bj,(packed.2 126 (by decide)).trans (keepPsi.trans psi),
    (packed.2 12 (by decide)).trans (keepCj.trans cj),?_⟩
  rw [packed.1,keep 8 (by decide),keep 9 (by decide),keep 16 (by decide),keep 10 (by decide),
    keepPsi,attr,c0,rm,w,psi]
  rfl

/-- The machine produces three fields of the specified hybrid view and the complete key witness from one
draw, including their correlations. -/
theorem sampled_rows_law (i : ρ × ρ) (x : Growing.Attribute a) :
    (((liftP (by decide : 5 ≤ 632) (sample par a)).seq (rowProgram hbits par a)).law
      (io2 (R := 632) (true :: (inst5Enc (N := degree m) (K := modulusBits m) (k := digits m)
        (Conf.d par)).enc i) (Growing.encAttribute a x) [])).map (fun s => (s 332,s 126,s 12,s 510)) =
      (coins hbits par a).map fun r =>
        let z := fiveOutput S t i x r.1 r.2.1 r.2.2.1 r.2.2.2
        let v := z.1
        ((Encryption.errorCodec (N := degree m) hbits a).enc v.1.Bj,
          (FixedEnc.fun (α := Input a) (matEnc (N := degree m) (K := modulusBits m)
            (Fin 2) (Fresh.Col (digits m)))).enc v.2.Ψ,
          (Encryption.errorCodec (N := degree m) hbits a).enc v.2.cj,(witnessCodec S t).enc z.2) := by
  have : NeZero (Conf.d par) := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
  rw [law_seq,draw_law hbits par a (Nat.two_pow_pos _) (Nat.two_pow_pos _),
    PMF.bind_map,PMF.map_bind,← PMF.bind_pure_comp]
  apply PMF.bind_congr_on_support
  intro r mem
  obtain ⟨out,run,_,_,bj,psi,cj,w⟩ := rowProgram_law S t i x r mem
  change ((rowProgram hbits par a).law _).map _ = PMF.pure _
  rw [run,PMF.pure_map]
  exact congrArg PMF.pure (Prod.ext bj (Prod.ext psi (Prod.ext cj w)))

end

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five
