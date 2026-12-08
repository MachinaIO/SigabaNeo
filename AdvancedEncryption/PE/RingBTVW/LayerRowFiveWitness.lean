import PE.RingBTVW.LayerRowFiveArithmetic
import PE.RingBTVW.LayerRowBlockCost

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open RingBTVW.Prog Family Fresh PE.BranchingProgram Matrix Cslib Cslib.Probability

set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

variable {N K k : ℕ} (hk : 2^K < 2^k) (c : Conf N K k) (n : ℕ)
local notation "I" => Input n × BI N k
local notation "J" => I × Fresh.Col k
local notation "mat" => matEnc (N := N) (K := K) (Fin c.d) (Fresh.Col k)

private def positions := (Enum.list (α := I)).flatMap fun j =>
  (List.finRange c.d).flatMap fun a => (Enum.list (α := Fresh.Col k)).map fun col => (j,(a,col))

private theorem binaryMatrices (w : J → Fin c.d → Bool) :
    selW (positions (N := N) c n).length (N*K)
      (trW (Enum.list (α := I)).length (2*k) c.d 1 0 ((columnsCodec (N := N) c n).enc w)) (oneW N K) [] =
      (FixedEnc.fun (α := I) mat).enc (wMat (S := paramsAt (N := N) n hk) w) := by
  have hw : (columnsCodec (N := N) c n).enc w =
      (Enum.list (α := I)).flatMap fun j => (Enum.list (α := Fresh.Col k)).flatMap fun col =>
        (List.finRange c.d).flatMap fun a => [w (j,col) a] := by
    rw [columnsCodec,funEnc_flatMap]
    change ((Enum.list (α := I)).product _).flatMap _ = _
    rw [Algo.flatMap_product]
    congr 1; funext j; congr 1; funext col
    rw [funEnc_flatMap]; rfl
  have tr := trW_flatMap (Enum.list (α := I)) (Enum.list (α := Fresh.Col k)) (List.finRange c.d)
    (fun j col a => [w (j,col) a]) 1 0 (fun _ _ _ => rfl)
  rw [len_col,List.length_finRange] at tr
  have bits : trW (Enum.list (α := I)).length (2*k) c.d 1 0 ((columnsCodec (N := N) c n).enc w) =
      (positions (N := N) c n).map fun q => w (q.1,q.2.2) q.2.1 := by
    rw [hw,tr,positions,List.map_flatMap]
    congr 1; funext j
    rw [List.replicate_zero,List.append_nil,List.map_flatMap]
    congr 1; funext a
    rw [List.map_map,flatMap_single]; rfl
  have one : (oneW N K).length = N*K := by rw [← enc_one]; exact (ringEnc N K).length _
  rw [bits,selW_map,funEnc_flatMap,positions,List.flatMap_assoc]
  congr 1; funext j
  rw [List.flatMap_assoc,matEnc_flatMap]
  congr 1; funext a
  rw [List.flatMap_map]
  congr 1; funext col
  simp only [wMat,Matrix.of_apply,bitVal]
  cases w (j,col) a
  · simp [takeD_nil,enc_zeroR,zeroW]
  · simp [takeD_of_length' one,enc_one]

/-- Convert the sampler's column-major representations to the row-major R and W
fields consumed by the simulated key handler. -/
def witnessMatrices :=
  (frame ⟨vTr 16 4,by decide⟩ (trB (n*8) (2*k) c.d (N*K) 0)).seq <|
  (frame ⟨vTr 17 6,by decide⟩ (trB (Enum.list (α := I)).length (2*k) c.d 1 0)).seq <|
  (frame ⟨vOne 18,by decide⟩ (oneB N K)).seq
    (frame ⟨vSel 10 17 18 19,by decide⟩ (selB (positions (N := N) c n).length (N*K)))

private def witnessSpace (entries rows cols digit word : ℕ) :=
  sizeTrB entries digit cols word 0 + sizeTrB rows digit cols 1 0 +
    (word+1) + sizeSelB (rows*(cols*digit)) word

private def witnessTime (entries rows cols digit N K M : ℕ) :=
  timeTrB entries digit cols (N*K) 0 M + (timeTrB rows digit cols 1 0 M +
    (timeOneB N K M + timeSelB (rows*(cols*digit)) (N*K) M))

private theorem position_count :
    (positions (N := N) c n).length = (Enum.list (α := I)).length * (c.d*(2*k)) := by
  unfold positions
  rw [length_flatMap_const' _ (c.d*(2*k))]
  intro j
  rw [length_flatMap_const' _ (2*k),List.length_finRange]
  intro a
  rw [List.length_map,Algo.len_col]

theorem witnessMatrices_budget (M : ℕ)
    (room : witnessSpace (n*8) (Enum.list (α := I)).length c.d (2*k) (N*K) ≤ M) :
    UBZ 20 (witnessMatrices c n) M
      (witnessTime (n*8) (Enum.list (α := I)).length c.d (2*k) N K M) M := by
  unfold witnessSpace at room
  unfold witnessMatrices witnessTime
  rw [position_count]
  exact (UBZ.frame _ (by decide) (ub_trB _ _ _ _ _ M (by omega)) le_rfl).seq <|
    (UBZ.frame _ (by decide) (ub_trB _ _ _ _ _ M (by omega)) le_rfl).seq <|
    (UBZ.frame _ (by decide) (ub_oneB N K M (by omega) (by omega)) le_rfl).seq
    (UBZ.frame _ (by decide) (ub_selB _ _ M (by omega)) le_rfl)

/-- Polynomial code size, clock, and exit tape lengths for both transpositions and
binary-to-ring expansion. The input capacity may be any polynomial family. -/
theorem witnessMatrices_resources (S : ℕ) :
    RowBlock 20 (fun t =>
      let m := parameterIndex S (t+1)
      witnessMatrices (config m (predicateBound S (t+1))) (t+1)) := by
  let m t := parameterIndex S (t+1)
  let rows t := (Enum.list (α := Input (t+1) × BI (degree (m t)) (digits (m t)))).length
  have hn := (ring_upper S).succIndex
  have hk := (width_upper S).succIndex
  have hd := (digits_upper S).succIndex
  have hc : PolyCost (fun t => (config (m t) (predicateBound S (t+1))).d) 6 := (columns_upper S).succIndex
  have dg := (PolyCost.const 2).mul hd
  have ent := PolyCost.index.succIndex.mul (PolyCost.const 8)
  have row : PolyCost rows 9 := by
    simp only [rows,BI,Enum.length_prod,Algo.len_fin]
    exact ent.mul ((PolyCost.const 2).mul (((PolyCost.const 2).mul hd).mul (hd.mul hn)))
  simp only [witnessMatrices,position_count]
  apply RowBlock.seq (RowBlock.embed _ (by decide) (RowBlock.transpose ent dg hc (hn.mul hk) (PolyCost.const 0)))
  apply RowBlock.seq (RowBlock.embed _ (by decide) (RowBlock.transpose row dg hc (PolyCost.const 1) (PolyCost.const 0)))
  exact (RowBlock.embed _ (by decide) (RowBlock.one hn hk)).seq
    (RowBlock.embed _ (by decide) (RowBlock.selectBits (row.mul (hc.mul dg)) (hn.mul hk)))

theorem witnessMatrices_wf : (witnessMatrices c n).WF := ⟨wf_trB ..,wf_trB ..,wf_oneB ..,wf_selB ..⟩

theorem witnessMatrices_law (hN : 0 < N) (hK : 0 < K) (r : CoinFields c n) (s : Store 82)
    (clean : Blank20 s) (zero : s 19 = []) (rm : s 4 = (Encryption.randomMatrixCodec c n).enc r.2.2.1)
    (cols : s 6 = (columnsCodec (N := N) c n).enc r.2.1) :
    ∃ out, (witnessMatrices c n).law s = PMF.pure out ∧
      out 16 = (FixedEnc.fun (α := Input n) mat).enc r.2.2.1 ∧
      out 10 = (FixedEnc.fun (α := I) mat).enc (wMat (S := paramsAt (N := N) n hk) r.2.1) ∧
      ∀ j : Fin 82, j.val ∉ [10,16,17,18] → out j = s j := by
  have word : (Encryption.randomMatrixCodec c n).enc r.2.2.1 =
      (FixedEnc.fun (α := Input n) (matEnc (N := N) (K := K) (Fresh.Col k) (Fin c.d))).enc
        (fun i => (r.2.2.1 i)ᵀ) := by rw [Encryption.randomMatrixCodec,funEnc_flatMap,funEnc_flatMap]; rfl
  have transposed : trW (n*8) (2*k) c.d (N*K) 0 ((Encryption.randomMatrixCodec c n).enc r.2.2.1) =
      (FixedEnc.fun (α := Input n) mat).enc r.2.2.1 := by
    rw [word,trW_fun_matEnc' (len_fin (n*8)) len_col (len_fin c.d)]
    rfl
  rw [witnessMatrices,law_seq,plc_trB' _ _ _ _ _ _ _ _ s clean rm transposed,PMF.pure_bind,
    law_seq,plc_trB' _ _ _ _ _ _ _ _ _ (by bl20) (by simpa using cols)
      (rfl : trW (Enum.list (α := I)).length (2*k) c.d 1 0 ((columnsCodec (N := N) c n).enc r.2.1) = _),
    PMF.pure_bind,law_seq,plc_oneB _ _ hN hK _ (by bl20),PMF.pure_bind,
    plc_selB' _ _ _ _ _ _ _ _ (by bl20) (by simp) (by simp) (by simpa using zero)
      (binaryMatrices hk c n r.2.1)]
  refine ⟨_,rfl,by simp,by simp,fun j h => ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  have neq (q : Fin 82) (h' : j.val ≠ q.val) : j ≠ q := fun e => h' (congrArg Fin.val e)
  simp [neq 10 (by tauto),neq 16 (by tauto),neq 17 (by tauto),neq 18 (by tauto)]

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five
