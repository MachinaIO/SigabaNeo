import PE.RingBTVW.LayerRowGsw
import PE.RingBTVW.LayerRowFiveWitness

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices
open RingBTVW.Prog Family Fresh PE.BranchingProgram Matrix Cslib Cslib.Probability

set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

/-- Inputs on the scalar-row registers and disjoint scratch for the GSW computation. -/
private def ports : Fin 120 ↪ Fin 634 where
  toFun i := ⟨if i.val = 1 then 2 else if i.val = 39 then 3 else if i.val = 10 then 4
    else if i.val = 5 then 1 else 82+i.val,by split_ifs <;> omega⟩
  inj' := by intro i j h; have v := congrArg Fin.val h; apply Fin.ext; dsimp at v; split_ifs at v <;> omega

theorem outside_frame {m b : ℕ} (e : Fin m ↪ Fin b) {j : Fin b} (outside : ∀ i, e i ≠ j)
    (s : Store b) (inner : Store m) : embedF e s inner j = s j := by
  rcases embedF_cases e s inner j with h | ⟨i,h,_⟩
  · exact h.2
  · exact (outside i h).elim

variable {N K k : ℕ} (hk : 2^K < 2^k) (c : Conf N K k) (n : ℕ)
local notation "instEnc" => inst5Enc (N := N) (K := K) (k := k) c.d
local notation "instT" => Pub (Fin c.d) (Rg N K) k × Pub (Fin c.d) (Rg N K) k
local notation "row" => matEnc (N := N) (K := K) (Fin 1) (Fin c.d)
local notation "ringS" => paramsAt (N := N) n hk

local notation "I" => Input n × Fin 2 × Fresh.Col k × Fin k × Fin N
local notation "J" => I × Fresh.Col k

private theorem encodedRows (e : I → Matrix (Fin 1) (Fresh.Col k) (Rg N K)) :
    (Encryption.errorCodec (N := N) hk n).enc e =
      (Enum.list (α := J)).flatMap fun jc => (ringEnc N K).enc (e jc.1 0 jc.2) := by
  change (FixedEnc.fun (α := I) (matEnc (N := N) (K := K) (Fin 1) (Fresh.Col k))).enc e = _
  rw [funEnc_flatMap]
  change _ = ((Enum.list (α := I)).product (Enum.list (α := Fresh.Col k))).flatMap _
  rw [Algo.flatMap_product]
  congr 1
  funext j
  rw [matEnc_flatMap,enum_fin_one,List.flatMap_cons,List.flatMap_nil,List.append_nil]

/-- Apply the same binary columns to a public or ciphertext row and add its offsets. -/
def hashRows := frame ⟨vHash 12 6 3 11,by decide⟩
  (hashB (Enum.list (α := J)).length c.d N K)

theorem hashRows_wf : (hashRows c n).WF := wf_hashB ..

theorem hashRows_law (s : Store 82) (clean : Blank20 s)
    (w : J → Fin c.d → Bool) (v : Matrix (Fin 1) (Fin c.d) (Rg N K))
    (e : I → Matrix (Fin 1) (Fresh.Col k) (Rg N K))
    (hw : s 6 = (columnsCodec (N := N) c n).enc w) (hv : s 3 = (row).enc v)
    (he : s 11 = (Encryption.errorCodec (N := N) hk n).enc e) :
    (hashRows c n).law s = PMF.pure (Function.update s 12
      ((Encryption.errorCodec (N := N) hk n).enc fun j => v * wMat (S := ringS) w j + e j)) := by
  apply plc_hashB' _ _ _ _ _ _ _ _ clean hw hv he
  have word := hashW_flatMap (Enum.list (α := J)) c.d w (fun a => v 0 a)
    (fun jc => e jc.1 0 jc.2)
  have colsWord : (columnsCodec (N := N) c n).enc w =
      (Enum.list (α := J)).flatMap fun j => (List.finRange c.d).map (w j) := by
    rw [columnsCodec,funEnc_flatMap]
    congr 1
    funext j
    rw [funEnc_flatMap]
    exact flatMap_single _ _
  rw [colsWord,row_flatMap,encodedRows hk n,word,encodedRows hk n]
  congr 1
  funext jc
  congr 1
  simp only [Matrix.add_apply,Matrix.mul_apply,wMat,Matrix.of_apply,bitVal,mul_ite,mul_one,mul_zero]
  rfl

def columnOffset := (fixLen instEnc + (N*K+0))+1
private def errorOffset := (fixLen instEnc + (N*K + (fixLen (columnsCodec (N := N) c n) +
  (fixLen (Encryption.randomMatrixCodec c n) + 0))))+1

theorem columns_read (i : instT) (r : CoinFields c n) :
     takeD (fixLen (columnsCodec (N := N) c n)) (((true :: (instEnc).enc i) ++ (coinsCodec hk c n).enc r).drop (columnOffset c)) =
      (columnsCodec (N := N) c n).enc r.2.1 := by
    change takeD _ (((instEnc).enc i ++ ((ringEnc N K).enc r.1 ++
      ((columnsCodec (N := N) c n).enc r.2.1 ++ _))).drop
        (fencLen instEnc + (fencLen (ringEnc N K) + 0))) = _
    simp only [drop_enc]
    exact takeD_enc_app _ _ _

private def hashTail :=
  (frame ⟨vGet 6 0,by decide⟩ (getB (columnOffset c) (fixLen (columnsCodec (N := N) c n)))).seq <|
  (frame ⟨vGet 11 0,by decide⟩ (getB (errorOffset c n) (fixLen (Encryption.errorCodec (N := N) hk n)))).seq
  (hashRows c n)

private theorem hashTail_law (i : instT) (r : CoinFields c n) (s : Store 82)
    (clean : Blank20 s) (raw : s 0 = (true :: (instEnc).enc i) ++ (coinsCodec hk c n).enc r)
    (v : Matrix (Fin 1) (Fin c.d) (Rg N K)) (hv : s 3 = (row).enc v) :
    (hashTail hk c n).law s = PMF.pure (Function.update (Function.update (Function.update s
      6 ((columnsCodec (N := N) c n).enc r.2.1)) 11 ((Encryption.errorCodec (N := N) hk n).enc r.2.2.2))
      12 ((Encryption.errorCodec (N := N) hk n).enc fun j => v * wMat (S := ringS) r.2.1 j + r.2.2.2 j)) := by
  have readCols := columns_read hk c n i r
  rw [← raw] at readCols
  have readErr : takeD (fixLen (Encryption.errorCodec (N := N) hk n)) ((s 0).drop (errorOffset c n)) =
      (Encryption.errorCodec (N := N) hk n).enc r.2.2.2 := by
    rw [raw]
    change takeD _ (((instEnc).enc i ++ ((ringEnc N K).enc r.1 ++ ((columnsCodec (N := N) c n).enc r.2.1 ++
      ((Encryption.randomMatrixCodec c n).enc r.2.2.1 ++ (Encryption.errorCodec (N := N) hk n).enc r.2.2.2)))).drop
      (fencLen instEnc + (fencLen (ringEnc N K) + (fencLen (columnsCodec (N := N) c n) +
        (fencLen (Encryption.randomMatrixCodec c n) + 0))))) = _
    simp only [drop_enc]
    exact takeD_enc _ _
  rw [hashTail,law_seq,plc_getB' _ _ _ _ _ _ clean rfl readCols,PMF.pure_bind,
    law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp) readErr,PMF.pure_bind]
  apply hashRows_law
  · bl20
  · simp
  · simpa using hv
  · simp

private def offset := (fixLen instEnc + (N*K + (fixLen (columnsCodec (N := N) c n) + 0))) + 1
private def prepareInput := ((baseRow N K k c.d).seq (frame ⟨vGet 4 0,by decide⟩
  (getB (offset c n) (fixLen (Encryption.randomMatrixCodec c n))))).seq (hashTail hk c n)

private def prepare := (prepareInput hk c n).seq ((witnessMatrices c n).seq
  ((XProg.prog (.prim (.copy 8 1))).seq (XProg.prog (.prim (.copy 9 3)))))

/-- Resource bounds for the complete deterministic prefix that reads the tagged sample,
forms its affine row and prepares both witness matrices for the GSW interpreter. -/
theorem prepare_resources (S : ℕ) :
    RowBlock 20 (fun t => let m := parameterIndex S (t+1)
      prepare (digit_capacity m) (config m (predicateBound S (t+1))) (t+1)) := by
  have hn := (ring_upper S).succIndex
  have hk := (width_upper S).succIndex
  have hd := (digits_upper S).succIndex
  have hc : PolyCost (fun t => (config (parameterIndex S (t+1)) (predicateBound S (t+1))).d) 6 :=
    (columns_upper S).succIndex
  have idx : PolyCost (fun t : ℕ => t) 1 := PolyCost.index
  let m t := parameterIndex S (t+1)
  have attrCount : PolyCost (fun t => (Enum.list (α := Input (t+1))).length) 1 := by
    simp only [Input, Algo.len_fin]
    exact PolyCost.index.succIndex.mul (PolyCost.const 8)
  have indexCount : PolyCost (fun t => (Enum.list (α := BI (degree (m t)) (digits (m t)))).length) 8 := by
    simp only [BI,Enum.length_prod,Algo.len_fin]
    exact (PolyCost.const 2).mul (((PolyCost.const 2).mul hd).mul (hd.mul hn))
  have base := baseRow_resources S
  have witness := witnessMatrices_resources S
  simp only [prepare,prepareInput,offset,hashTail,hashRows,columnOffset,errorOffset,fixLen,
    Enum.length_prod,Algo.len_fin]
  repeat' first | with_reducible exact witness
                | with_reducible apply RowBlock.seq
                | with_reducible apply RowBlock.embed (j := 2) _ (by decide +kernel)
                | with_reducible apply RowBlock.embed (j := 4) _ (by decide +kernel)
                | with_reducible apply RowBlock.get | with_reducible apply RowBlock.hashRows
                | with_reducible exact RowBlock.copy _ _ (by decide +kernel)
                | with_reducible exact attrCount | with_reducible exact indexCount | with_reducible exact hn | with_reducible exact hk | with_reducible exact hd
                | with_reducible exact hc | with_reducible exact idx | with_reducible exact PolyCost.const _
                | with_reducible apply PolyCost.add | with_reducible apply PolyCost.mul
  exact base

local notation "rowMat" => matEnc (N := N) (K := K) (Fin c.d) (Fresh.Col k)

private theorem prepare_law (hN : 0 < N) (hK : 0 < K) (i : instT) (r : CoinFields c n) (attr : List Bool) :
    let raw := (true :: (instEnc).enc i) ++ (coinsCodec hk c n).enc r
    ∃ s, (prepare hk c n).law (ioS (R := 80) raw attr []) = PMF.pure s ∧
      s 0 = raw ∧ s 8 = attr ∧ s 9 = (row).enc (Fresh.scalar r.1 * i.1.1 + i.2.1) ∧
      s 16 = (FixedEnc.fun (α := Input n) rowMat).enc r.2.2.1 ∧
      s 10 = (FixedEnc.fun (α := I) rowMat).enc (wMat (S := ringS) r.2.1) ∧
      s 1 = attr ∧ s 2 = (row).enc i.1.1 ∧ s 3 = (row).enc (Fresh.scalar r.1 * i.1.1 + i.2.1) ∧
      s 4 = (Encryption.randomMatrixCodec c n).enc r.2.2.1 ∧
      s 12 = (Encryption.errorCodec (N := N) hk n).enc (fun j =>
        (Fresh.scalar r.1 * i.1.1 + i.2.1) * wMat (S := ringS) r.2.1 j + r.2.2.2 j) := by
  intro raw
  let tail := (tailCodec hk c n).enc r.2
  let word := true :: ((instEnc).enc i ++ ((ringEnc N K).enc r.1 ++ tail))
  have eq : raw = word := rfl
  have read : takeD (fixLen (Encryption.randomMatrixCodec c n)) (word.drop (offset c n)) =
      (Encryption.randomMatrixCodec c n).enc r.2.2.1 := by
    change takeD _ (((instEnc).enc i ++ ((ringEnc N K).enc r.1 ++
      ((columnsCodec (N := N) c n).enc r.2.1 ++ ((Encryption.randomMatrixCodec c n).enc r.2.2.1 ++
        (Encryption.errorCodec (N := N) hk n).enc r.2.2.2)))).drop
        (fencLen instEnc + (fencLen (ringEnc N K) + (fencLen (columnsCodec (N := N) c n) + 0)))) = _
    simp only [drop_enc]
    exact takeD_enc_app _ _ _
  rw [eq,prepare,law_seq,prepareInput,law_seq,law_seq,baseRow_law c.d i r.1 tail attr,PMF.pure_bind]
  have blank : Blank20 (ioS (R := 80) word attr []) := blank20_ioS _ _
  rw [plc_getB' _ _ _ _ _ _ (by bl20) (by simp [ioS,word]) read]
  rw [PMF.pure_bind,hashTail_law hk c n i r _ (by bl20) (by simp [ioS]; rfl)
    (Fresh.scalar r.1 * i.1.1 + i.2.1) (by simp)]
  rw [PMF.pure_bind,law_seq]
  generalize entry : (Function.update _ (12 : Fin 82) _) = start
  obtain ⟨v,run,rm,w,keep⟩ := witnessMatrices_law hk c n hN hK r start (by rw [← entry]; bl20)
    (by simp [← entry,ioS]) (by simp [← entry]) (by simp [← entry])
  rw [run,PMF.pure_bind,law_seq,XProg.law_prim,PMF.pure_bind,XProg.law_prim]
  simp only [Prim.apply]
  refine ⟨_,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [keep 0 (by decide),keep 1 (by decide),keep 2 (by decide),keep 3 (by decide),
    keep 4 (by decide),keep 12 (by decide),← entry,ioS,word,rm,w]

def gswProgram := (liftP (by decide : 80 ≤ 632) (prepare hk c n)).seq
  (frame ports (.prog (RowGsw.program N K k c.d n)))

/-- The tagged row prefix supplies all inputs to the framed GSW computation. -/
theorem gswProgram_resources (S : ℕ) :
    RowStage 20 634 (fun t => let m := parameterIndex S (t+1)
      gswProgram (digit_capacity m) (config m (predicateBound S (t+1))) (t+1)) := by
  unfold gswProgram
  apply RowStage.seq (j := 634)
  · apply RowStage.widen (j := 20) _ (by decide)
    exact RowBlock.embed _ (fun _ => Iff.rfl) (prepare_resources S)
  · exact RowBlock.embed ports (fun i => iff_of_true (ports i).isLt i.isLt) (RowGsw.program_resources S)

theorem gswProgram_wf : (gswProgram hk c n).WF :=
  ⟨wf_liftP _ (show (prepare hk c n).WF from ⟨⟨⟨baseRow_wf _,wf_getB ..⟩,wf_getB ..,wf_getB ..,hashRows_wf ..⟩,witnessMatrices_wf ..,trivial,trivial⟩),RowGsw.program_wf ..⟩

/-- At the deterministic evaluator's actual entry, the machine reads the sampled
matrices itself and writes the entire Ψ field of hybrid five on tape 126. -/
theorem gswProgram_law (hN : 0 < N) (hK : 0 < K) (i : instT) (x : Growing.Attribute n)
    (r : CoinFields c n) (mem : r ∈ (coins hk c n).support) :
    let raw := (true :: (instEnc).enc i) ++ (coinsCodec hk c n).enc r
    ∃ s, (gswProgram hk c n).law (io2 (R := 632) raw (Growing.encAttribute n x) []) = PMF.pure s ∧
      s 0 = raw ∧ s 8 = Growing.encAttribute n x ∧
      s 9 = (row).enc (Fresh.scalar r.1 * i.1.1 + i.2.1) ∧
      s 16 = (FixedEnc.fun (α := Input n) rowMat).enc r.2.2.1 ∧
      s 10 = (FixedEnc.fun (α := I) rowMat).enc (wMat (S := ringS) r.2.1) ∧ s 12 = (Encryption.errorCodec (N := N) hk n).enc (fun j =>
        (Fresh.scalar r.1 * i.1.1 + i.2.1) * wMat (S := ringS) r.2.1 j + r.2.2.2 j) ∧
      s 126 = (FixedEnc.fun (α := Input n) (matEnc (N := N) (K := K) (Fin 2) (Fresh.Col k))).enc
        (fun j => gswPK i.1.1 (Fresh.scalar r.1 * i.1.1 + i.2.1) * r.2.2.1 j +
          bitR (R := Rg N K) (inputBits x j) • (ringS).Γ.G) := by
  intro raw
  have hr : r.2.2.1 ∈ (lawRmBin (S := ringS) (Wd := Fin c.d)).support := by
    simp only [coins,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at mem
    obtain ⟨_,_,_,_,_,ok,_,_,rfl⟩ := mem
    exact ok
  let attr := Growing.encAttribute n x
  obtain ⟨s0,law,raw0,attr8,c9,rm16,w10,attr0,b0,c0,rm,cj⟩ := prepare_law hk c n hN hK i r attr
  let s := embedF (liftE (by decide : 80 ≤ 632)) (ioS (R := 632) raw attr []) s0
  have lifted : (liftP (by decide : 80 ≤ 632) (prepare hk c n)).law (ioS (R := 632) raw attr []) = PMF.pure s := by
    rw [law_liftP,law,PMF.pure_map]
  change (liftP _ (prepare hk c n)).law (io2 (R := 632) raw (Growing.encAttribute n x) []) = PMF.pure s at lifted
  rw [gswProgram,law_seq]

  rw [lifted,PMF.pure_bind,law_frame,law_prog,Tape.Prog.law_eq_run_of_coinFree _ (show
    (RowGsw.program N K k c.d n).CoinFree from Bool.and_eq_true_iff.mpr ⟨setTapes_det ..,rfl⟩),PMF.pure_map]
  refine ⟨_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [outside_frame ports (by decide +kernel : ∀ j, ports j ≠ 0)]
    exact (embedF_apply_self (liftE (by decide : 80 ≤ 632)) _ s0 0).trans raw0
  · rw [outside_frame ports (by decide +kernel : ∀ j, ports j ≠ 8)]
    exact (embedF_apply_self (liftE (by decide : 80 ≤ 632)) _ s0 8).trans attr8
  · rw [outside_frame ports (by decide +kernel : ∀ j, ports j ≠ 9)]
    exact (embedF_apply_self (liftE (by decide : 80 ≤ 632)) _ s0 9).trans c9
  · rw [outside_frame ports (by decide +kernel : ∀ j, ports j ≠ 16)]
    exact (embedF_apply_self (liftE (by decide : 80 ≤ 632)) _ s0 16).trans rm16
  · rw [outside_frame ports (by decide +kernel : ∀ j, ports j ≠ 10)]
    exact (embedF_apply_self (liftE (by decide : 80 ≤ 632)) _ s0 10).trans w10
  · rw [outside_frame ports (by decide +kernel : ∀ j, ports j ≠ 12)]
    exact (embedF_apply_self (liftE (by decide : 80 ≤ 632)) _ s0 12).trans cj
  change embedF ports _ _ (ports 44) = _
  rw [embedF_apply_self]
  apply RowGsw.output hk c hN hK _ _ _ _ hr
  · exact (embedF_apply_self (liftE (by decide : 80 ≤ 632)) _ s0 2).trans b0
  · exact (embedF_apply_self (liftE (by decide : 80 ≤ 632)) _ s0 3).trans c0
  · exact (embedF_apply_self (liftE (by decide : 80 ≤ 632)) _ s0 4).trans rm
  · exact (embedF_apply_self (liftE (by decide : 80 ≤ 632)) _ s0 1).trans attr0

/-- Sample the four fields and compute the Ring-GSW rows from the same sample. -/
noncomputable def drawGsw := (liftP (by decide : 5 ≤ 632) (sample c n)).seq (gswProgram hk c n)

theorem drawGsw_wf : (drawGsw hk c n).WF :=
  ⟨wf_liftP _ (sample_wf ..),gswProgram_wf ..⟩

theorem drawGsw_law [NeZero c.d] (hN : 0 < N) (hK : 0 < K) (i : instT) (x : Growing.Attribute n) :
    ((drawGsw hk c n).law (io2 (R := 632) (true :: (instEnc).enc i) (Growing.encAttribute n x) [])).map
        (fun s => (s 12,s 126)) =
      (coins hk c n).map fun (r : CoinFields c n) =>
        ((Encryption.errorCodec (N := N) hk n).enc (fun j =>
          (Fresh.scalar r.1 * i.1.1 + i.2.1) * wMat (S := ringS) r.2.1 j + r.2.2.2 j),
        (FixedEnc.fun (α := Input n) (matEnc (N := N) (K := K) (Fin 2) (Fresh.Col k))).enc
          (fun j => gswPK i.1.1 (Fresh.scalar r.1 * i.1.1 + i.2.1) * r.2.2.1 j +
            bitR (R := Rg N K) (inputBits x j) • (ringS).Γ.G)) := by
  rw [drawGsw,law_seq,draw_law hk c n hN hK,PMF.bind_map,PMF.map_bind,← PMF.bind_pure_comp]
  apply PMF.bind_congr_on_support
  intro r hr
  obtain ⟨s,run,_,_,_,_,_,hashed,actual⟩ := gswProgram_law hk c n hN hK i x r hr
  change ((gswProgram hk c n).law _).map _ = PMF.pure _
  rw [run,PMF.pure_map]
  simp only [hashed,actual]

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five
