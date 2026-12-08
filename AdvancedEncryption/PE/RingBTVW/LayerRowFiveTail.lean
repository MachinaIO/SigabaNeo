import PE.RingBTVW.LayerRowFivePublic
import PE.RingBTVW.Prog.Chal5

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open RingBTVW.Prog Family Fresh PE.BranchingProgram Matrix Cslib Cslib.Probability
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

variable {N K k : ℕ} (c : Conf N K k)
local notation "instEnc" => inst5Enc (N := N) (K := K) (k := k) c.d
local notation "instT" => Pub (Fin c.d) (Rg N K) k × Pub (Fin c.d) (Rg N K) k
local notation "D" => matEnc (N := N) (K := K) (Fin 1) (Fin c.d)
local notation "C" => matEnc (N := N) (K := K) (Fin 1) (Fresh.Col k)
local notation "R" => ringEnc N K
local notation "T" => matEnc (N := N) (K := K) (Fin 1) (TrapCol k)

private theorem flatInput (i : instT) (u : Rg N K) (tail : List Bool) :
    (instEnc).enc i ++ ((R).enc u ++ tail) =
    (D).enc i.1.1 ++ ((C).enc i.1.2.1 ++ ((C).enc i.1.2.2.1 ++ ((R).enc i.1.2.2.2 ++
      ((D).enc i.2.1 ++ ((C).enc i.2.2.1 ++ ((C).enc i.2.2.2.1 ++
        ((R).enc i.2.2.2.2 ++ ((R).enc u ++ tail)))))))) := by
  change (((D).enc i.1.1 ++ ((C).enc i.1.2.1 ++ ((C).enc i.1.2.2.1 ++ (R).enc i.1.2.2.2))) ++
    ((D).enc i.2.1 ++ ((C).enc i.2.2.1 ++ ((C).enc i.2.2.2.1 ++ (R).enc i.2.2.2.2)))) ++ ((R).enc u ++ tail) = _
  simp only [List.append_assoc]

/-- Compute the two trapdoor rows and the message-zero mask from the decoded
pair and the sampled scalar. The public base row and public mask are retained. -/
def tailProgram : XProg 82 :=
  (frame ⟨vGet 2 0,by decide⟩ (getB (0+1) (fencLen D))).seq <|
  (frame ⟨vGet 10 0,by decide⟩ (getB (o5a c+1) (fencLen C))).seq <|
  (frame ⟨vGet 11 0,by decide⟩ (getB (o5z c+1) (fencLen C))).seq <|
  (frame ⟨vGet 18 0,by decide⟩ (getB (o5p c+1) (fencLen R))).seq <|
  (frame ⟨vGet 14 0,by decide⟩ (getB (o5va c+1) (fencLen C))).seq <|
  (frame ⟨vGet 15 0,by decide⟩ (getB (o5vz c+1) (fencLen C))).seq <|
  (frame ⟨vGet 17 0,by decide⟩ (getB (o5vp c+1) (fencLen R))).seq <|
  (frame ⟨vGet 7 0,by decide⟩ (getB (o5x c+1) (fencLen R))).seq <|
  (frame ⟨vOne 19,by decide⟩ (oneB N K)).seq <|
  (frame ⟨vJoin 5 19 10 11,by decide⟩ (joinB (N*K) (rowL N K k) (rowL N K k))).seq <|
  (frame ⟨vMm 13 7 10,by decide⟩ (mmB 1 1 (2*k) N K)).seq <|
  (frame ⟨vAdd 10 13 14,by decide⟩ (addB (1*(2*k)) N K)).seq <|
  (frame ⟨vMm 13 7 11,by decide⟩ (mmB 1 1 (2*k) N K)).seq <|
  (frame ⟨vAdd 11 13 15,by decide⟩ (addB (1*(2*k)) N K)).seq <|
  (frame ⟨vJoin 8 7 10 11,by decide⟩ (joinB (N*K) (rowL N K k) (rowL N K k))).seq <|
  (frame ⟨vMm 15 7 18,by decide⟩ (mmB 1 1 1 N K)).seq <|
  (frame ⟨vAdd 13 15 17,by decide⟩ (addB 1 N K))

/-- Executable trapdoor and scalar ciphertext fields at the growing parameters. -/
theorem tailProgram_resources (S : ℕ) :
    RowBlock 20 (fun t => let m := parameterIndex S (t+1)
      tailProgram (config m (predicateBound S (t+1)))) := by
  have hn := (ring_upper S).succIndex
  have hk := (width_upper S).succIndex
  have hd := (digits_upper S).succIndex
  have hc : PolyCost (fun t => (config (parameterIndex S (t+1)) (predicateBound S (t+1))).d) 6 :=
    (columns_upper S).succIndex
  simp only [tailProgram,o5a,o5z,o5p,o5va,o5vz,o5vp,o5x,fD,fC,fR,fencLen,
    rowL,Algo.len_fin,Algo.len_col]
  with_reducible
    repeat' first | apply RowBlock.get | apply RowBlock.one | apply RowBlock.join
                  | apply RowBlock.matMul | apply RowBlock.addRows | apply RowBlock.seq
                  | apply RowBlock.embed (j := 2) _ (by decide +kernel)
                  | apply RowBlock.embed (j := 3) _ (by decide +kernel)
                  | apply RowBlock.embed (j := 4) _ (by decide +kernel)
                  | apply RowBlock.embed (j := 1) _ (by decide +kernel)
                  | exact hn | exact hk | exact hd | exact hc | exact PolyCost.const _
                  | apply PolyCost.add | apply PolyCost.mul


theorem tailProgram_wf : (tailProgram c).WF := by
  unfold tailProgram
  exact ⟨wf_getB ..,wf_getB ..,wf_getB ..,wf_getB ..,wf_getB ..,wf_getB ..,wf_getB ..,wf_getB ..,wf_oneB ..,wf_joinB ..,wf_mmB ..,wf_addB ..,wf_mmB ..,wf_addB ..,wf_joinB ..,wf_mmB ..,wf_addB ..⟩

theorem tailProgram_law (hN : 0 < N) (hK : 0 < K) (i : instT) (u : Rg N K)
    (tail : List Bool) (s : Store 82) (clean : Blank20 s)
    (raw : s 0 = true :: ((instEnc).enc i ++ ((R).enc u ++ tail))) :
    ∃ out, (tailProgram c).law s = PMF.pure out ∧ out 2 = (D).enc i.1.1 ∧
      out 5 = (T).enc (trapRowU i.1.2.1 i.1.2.2.1) ∧ out 18 = (R).enc i.1.2.2.2 ∧
      out 8 = (T).enc (trapRowE u (scalar u * i.1.2.1 + i.2.2.1) (scalar u * i.1.2.2.1 + i.2.2.2.1)) ∧
      out 13 = (R).enc (u*i.1.2.2.2+i.2.2.2.2) := by
  have word := flatInput c i u tail
  rw [word] at raw
  have f0 : takeD (fencLen D) ((s 0).drop (0+1)) = (D).enc i.1.1 := by
    rw [raw,List.drop_succ_cons]
    exact takeD_enc_app _ _ _
  have f1 : takeD (fencLen C) ((s 0).drop (o5a c+1)) = (C).enc i.1.2.1 := by
    rw [raw,List.drop_succ_cons]
    rw [o5a]; simp only [drop_enc]
    exact takeD_enc_app _ _ _
  have f2 : takeD (fencLen C) ((s 0).drop (o5z c+1)) = (C).enc i.1.2.2.1 := by
    rw [raw,List.drop_succ_cons]
    rw [o5z]; simp only [drop_enc]
    exact takeD_enc_app _ _ _
  have f3 : takeD (fencLen R) ((s 0).drop (o5p c+1)) = (R).enc i.1.2.2.2 := by
    rw [raw,List.drop_succ_cons]
    rw [o5p]; simp only [drop_enc]
    exact takeD_enc_app _ _ _
  have f5 : takeD (fencLen C) ((s 0).drop (o5va c+1)) = (C).enc i.2.2.1 := by
    rw [raw,List.drop_succ_cons]
    rw [o5va]; simp only [drop_enc]
    exact takeD_enc_app _ _ _
  have f6 : takeD (fencLen C) ((s 0).drop (o5vz c+1)) = (C).enc i.2.2.2.1 := by
    rw [raw,List.drop_succ_cons]
    rw [o5vz]; simp only [drop_enc]
    exact takeD_enc_app _ _ _
  have f7 : takeD (fencLen R) ((s 0).drop (o5vp c+1)) = (R).enc i.2.2.2.2 := by
    rw [raw,List.drop_succ_cons]
    rw [o5vp]; simp only [drop_enc]
    exact takeD_enc_app _ _ _
  have f8 : takeD (fencLen R) ((s 0).drop (o5x c+1)) = (R).enc u := by
    rw [raw,List.drop_succ_cons]
    rw [o5x]; simp only [drop_enc]
    exact takeD_enc_app _ _ _
  unfold tailProgram
  rw [law_seq,plc_getB' _ _ _ _ _ _ clean rfl f0,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp) f1,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp) f2,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp) f3,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp) f5,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp) f6,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp) f7,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp) f8,PMF.pure_bind]
  rw [law_seq,plc_oneB _ _ hN hK _ (by bl20),PMF.pure_bind,
    law_seq,plc_joinB' _ _ _ _ _ _ _ _ _ (by bl20) (by simp) (by simp) (by simp)
      (trapU_word i.1.2.1 i.1.2.2.1),PMF.pure_bind]
  rw [law_seq,plc_mmB' _ _ _ _ _ _ _ _ (by bl20) (by simp) (by simp) (len_ring _)
    (by rw [len_rowC]; ring) (mm_scalarC u i.1.2.1),PMF.pure_bind,
    law_seq,plc_addB' _ _ _ _ _ _ (by bl20) (by simp) (by simp) (len_rowC _) (len_rowC _)
      (matAddW_matEnc' (len_fin 1) len_col (scalar u * i.1.2.1) i.2.2.1),PMF.pure_bind]
  rw [law_seq,plc_mmB' _ _ _ _ _ _ _ _ (by bl20) (by simp) (by simp) (len_ring _)
    (by rw [len_rowC]; ring) (mm_scalarC u i.1.2.2.1),PMF.pure_bind,
    law_seq,plc_addB' _ _ _ _ _ _ (by bl20) (by simp) (by simp) (len_rowC _) (len_rowC _)
      (matAddW_matEnc' (len_fin 1) len_col (scalar u * i.1.2.2.1) i.2.2.2.1),PMF.pure_bind]
  rw [law_seq,plc_joinB' _ _ _ _ _ _ _ _ _ (by bl20) (by simp) (by simp) (by simp)
    (c15_word u (scalar u * i.1.2.1 + i.2.2.1) (scalar u * i.1.2.2.1 + i.2.2.2.1)),PMF.pure_bind,
    law_seq,plc_mmB' _ _ _ _ _ _ _ _ (by bl20) (by simp) (by simp) (len_ring _) (len_ring _)
      (ring_mul_word u i.1.2.2.2),PMF.pure_bind,
    plc_addB' _ _ _ _ _ _ (by bl20) (by simp) (by simp) (len_ring1 _) (len_ring1 _)
      (ring_add_word (u*i.1.2.2.2) i.2.2.2.2)]
  exact ⟨_,rfl,by simp,by simp,by simp,by simp,by simp⟩

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five
