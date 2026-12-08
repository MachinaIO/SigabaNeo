import PE.RingBTVW.LayerRowThreeArithmetic

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Three
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices
open RingBTVW.Prog Family Fresh PE.BranchingProgram Matrix Cslib Cslib.Probability

set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

variable {N K k : ℕ} (c : Conf N K k)
local notation "D" => matEnc (N := N) (K := K) (Fin 1) (Fin c.d)
local notation "C" => matEnc (N := N) (K := K) (Fin 1) (Fresh.Col k)
local notation "E" => ringEnc N K
local notation "I₃" => inst3Enc (N := N) (K := K) (k := k)

private def order : List (Fin 82) := [4,2,12,5,14,15,16,17]

private def pack : Tape.Prog 82 :=
  (setTapes (fun j => if j = 0 then [true] else []) [0,18,19]).seq
    ((Tape.Prog.appL 0 18 19 order).seq
      (setTapes (fun _ => []) ((List.finRange 82).filter (fun j => j != 0 && j != 1))))

private theorem pack_cert : pack.WF ∧ pack.CoinFree :=
  Tape.Prog.wf_coinFree_seq ⟨setTapes_wf ..,setTapes_det ..⟩
    (Tape.Prog.wf_coinFree_seq ⟨Tape.Prog.wf_appL (by decide) (by decide) _,Tape.Prog.coinFree_appL ..⟩
      ⟨setTapes_wf ..,setTapes_det ..⟩)

private theorem pack_run (s : Store 82) :
    pack.run s = io2 (R := 80) (true :: (order.map s).flatten) (s 1) [] := by
  rw [pack,Tape.Prog.run_seq,Tape.Prog.run_seq,Tape.Prog.run_appL (by decide) (by decide) (by decide)]
  · funext i
    by_cases h : i = 0
    · subst i; simp [setTapes_run,io2,order]
    by_cases h' : i = 1
    · subst i; simp [setTapes_run,io2]
    have h0 : i.val ≠ 0 := fun e => h (Fin.ext e)
    have h1 : i.val ≠ 1 := fun e => h' (Fin.ext e)
    simp [setTapes_run,io2,h,h',h0,h1]
  · simp [setTapes_run]
  · simp [setTapes_run]
  · simp [order]

private def offset (field : ℕ) : ℕ :=
  ([fencLen C,fencLen C,fencLen D,fencLen E,fencLen E,fencLen D,fencLen C,fencLen C,
    fencLen E].take field).sum

private def parse : XProg 82 :=
  (frame ⟨vGet 2 0,by decide⟩ (getB (offset c 0+1) (fencLen C))).seq <|
  (frame ⟨vGet 3 0,by decide⟩ (getB (offset c 1+1) (fencLen C))).seq <|
  (frame ⟨vGet 4 0,by decide⟩ (getB (offset c 2+1) (fencLen D))).seq <|
  (frame ⟨vGet 5 0,by decide⟩ (getB (offset c 3+1) (fencLen E))).seq <|
  (frame ⟨vGet 6 0,by decide⟩ (getB (offset c 4+1) (fencLen E))).seq <|
  (frame ⟨vGet 7 0,by decide⟩ (getB (offset c 5+1) (fencLen D))).seq <|
  (frame ⟨vGet 8 0,by decide⟩ (getB (offset c 6+1) (fencLen C))).seq <|
  (frame ⟨vGet 9 0,by decide⟩ (getB (offset c 7+1) (fencLen C))).seq <|
  (frame ⟨vGet 10 0,by decide⟩ (getB (offset c 8+1) (fencLen E)))

private theorem parse_wf : (parse c).WF := by
  unfold parse
  exact ⟨wf_getB ..,wf_getB ..,wf_getB ..,wf_getB ..,wf_getB ..,wf_getB ..,wf_getB ..,wf_getB ..,wf_getB ..⟩

private theorem drop_field {α : Type} {w : ℕ} (f : FixedEnc α w) (a : α) (tail : List Bool) :
    ((f.enc a) ++ tail).drop (fencLen f) = tail := List.drop_left' (f.length a)

private theorem parse_law (ab : Inst3T N K k) (r : Fields c) (attr : List Bool) :
    let v := io2 (R := 80) ((true :: (I₃).enc ab) ++ (fieldCodec c).enc r) attr []
    ∃ o, (parse c).law v = PMF.pure o ∧ Blank20 o ∧ o 1 = attr ∧
      o 2 = (C).enc ab.1 ∧ o 3 = (C).enc ab.2 ∧ o 4 = (D).enc r.1 ∧
      o 5 = (E).enc r.2.1 ∧ o 6 = (E).enc r.2.2.1 ∧ o 7 = (D).enc r.2.2.2.1 ∧
      o 8 = (C).enc r.2.2.2.2.1 ∧ o 9 = (C).enc r.2.2.2.2.2.1 ∧ o 10 = (E).enc r.2.2.2.2.2.2 := by
  rcases ab with ⟨a,b⟩
  rcases r with ⟨B,p,σ,e₀,ea,ez,ep⟩
  dsimp only
  let raw := true :: ((C).enc a ++ ((C).enc b ++ ((D).enc B ++ ((E).enc p ++ ((E).enc σ ++ ((D).enc e₀ ++ ((C).enc ea ++ ((C).enc ez ++ ((E).enc ep)))))))))
  have input : ((true :: (I₃).enc (a,b)) ++ (fieldCodec c).enc (B,p,σ,e₀,ea,ez,ep)) = raw := by
    change true :: ((((C).enc a ++ (C).enc b)) ++ _) = _
    simp only [List.append_assoc]
    rfl
  rw [input]
  let v := io2 (R := 80) raw attr []
  have clean : Blank20 v := blank20_ioS raw attr
  have w0 : takeD (fencLen C) (raw.drop (offset c 0+1)) = (C).enc a := by
    unfold raw
    dsimp only [offset,List.take,List.sum_cons,List.sum_nil]
    rw [List.drop_succ_cons]
    exact takeD_enc_app _ _ _
  have w1 : takeD (fencLen C) (raw.drop (offset c 1+1)) = (C).enc b := by
    unfold raw
    dsimp only [offset,List.take,List.sum_cons,List.sum_nil]
    rw [List.drop_succ_cons]
    simp only [Nat.add_zero,drop_field]
    exact takeD_enc_app _ _ _
  have w2 : takeD (fencLen D) (raw.drop (offset c 2+1)) = (D).enc B := by
    unfold raw
    dsimp only [offset,List.take,List.sum_cons,List.sum_nil]
    rw [List.drop_succ_cons]
    simp only [Nat.add_zero,drop_enc,drop_field]
    exact takeD_enc_app _ _ _
  have w3 : takeD (fencLen E) (raw.drop (offset c 3+1)) = (E).enc p := by
    unfold raw
    dsimp only [offset,List.take,List.sum_cons,List.sum_nil]
    rw [List.drop_succ_cons]
    simp only [Nat.add_zero,drop_enc,drop_field]
    exact takeD_enc_app _ _ _
  have w4 : takeD (fencLen E) (raw.drop (offset c 4+1)) = (E).enc σ := by
    unfold raw
    dsimp only [offset,List.take,List.sum_cons,List.sum_nil]
    rw [List.drop_succ_cons]
    simp only [Nat.add_zero,drop_enc,drop_field]
    exact takeD_enc_app _ _ _
  have w5 : takeD (fencLen D) (raw.drop (offset c 5+1)) = (D).enc e₀ := by
    unfold raw
    dsimp only [offset,List.take,List.sum_cons,List.sum_nil]
    rw [List.drop_succ_cons]
    simp only [Nat.add_zero,drop_enc,drop_field]
    exact takeD_enc_app _ _ _
  have w6 : takeD (fencLen C) (raw.drop (offset c 6+1)) = (C).enc ea := by
    unfold raw
    dsimp only [offset,List.take,List.sum_cons,List.sum_nil]
    rw [List.drop_succ_cons]
    simp only [Nat.add_zero,drop_enc,drop_field]
    exact takeD_enc_app _ _ _
  have w7 : takeD (fencLen C) (raw.drop (offset c 7+1)) = (C).enc ez := by
    unfold raw
    dsimp only [offset,List.take,List.sum_cons,List.sum_nil]
    rw [List.drop_succ_cons]
    simp only [Nat.add_zero,drop_enc,drop_field]
    exact takeD_enc_app _ _ _
  have w8 : takeD (fencLen E) (raw.drop (offset c 8+1)) = (E).enc ep := by
    unfold raw
    dsimp only [offset,List.take,List.sum_cons,List.sum_nil]
    rw [List.drop_succ_cons]
    simp only [Nat.add_zero,drop_enc,drop_field]
    exact takeD_enc _ _
  unfold parse
  rw [law_seq,plc_getB' _ _ _ _ _ _ clean rfl w0,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp [v,io2]) w1,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp [v,io2]) w2,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp [v,io2]) w3,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp [v,io2]) w4,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp [v,io2]) w5,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp [v,io2]) w6,PMF.pure_bind]
  rw [law_seq,plc_getB' _ _ _ _ _ _ (by bl20) (by simp [v,io2]) w7,PMF.pure_bind]
  rw [plc_getB' _ _ _ _ _ _ (by bl20) (by simp [v,io2]) w8]
  exact ⟨_,rfl,by bl20,by simp [v,io2],by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩

def evaluate := (parse c).seq ((arithmetic c).seq (.prog pack))

theorem evaluate_wf : (evaluate c).WF := ⟨parse_wf c,arithmetic_wf c,pack_cert.1⟩

private theorem draw_law (X : ChiSampler c) (rows attr : List Bool) :
    (liftP (by decide : 5 ≤ 632) (sample c X)).law (io2 (R := 632) rows attr []) =
      (fields c).map fun r => io2 (R := 632) (rows ++ (fieldCodec c).enc r) attr [] := by
  let l := ioS (R := 5) rows attr []
  have small := sample_law c X l (show P5 l from ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩)
  change (liftP _ _).law (ioS rows attr []) = _
  rw [law_liftP,small,PMF.map_comp,PMF.map_comp]
  congr 1
  funext r
  have eq : Function.update l 0 (l 0 ++ (fieldCodec c).enc r) =
      ioS (R := 5) (rows ++ (fieldCodec c).enc r) attr [] := by
    funext i
    by_cases h : i = 0
    · subst i; rw [Function.update_self]; rfl
    · have hv : i.val ≠ 0 := fun e => h (Fin.ext e)
      simp [l,ioS,h,hv]
  exact (congrArg _ eq).trans (embedF_ioS _ rows attr _ attr [])

variable (S t : ℕ)
local notation "n" => (t+1)
local notation "m" => parameterIndex S n
local notation "par" => config m (predicateBound S n)
local notation "hbits" => digit_capacity m
local notation "κ" => digits m
local notation "kRow" => Matrix (Fin 1) (Fresh.Col κ) (Rg (degree m) (modulusBits m))
local notation "i₅" => inst5Enc (N := degree m) (K := modulusBits m) (k := κ) (Conf.d par)
local notation "i₃" => inst3Enc (N := degree m) (K := modulusBits m) (k := κ)

theorem evaluate_law (ab : kRow × kRow) (r : Fields par) (attr : List Bool) :
    (evaluate par).law (io2 (R := 80) ((true :: (i₃).enc ab) ++ (fieldCodec par).enc r) attr []) =
    PMF.pure (io2 (R := 80) (true :: (i₅).enc (virtualRows S t ab r)) attr []) := by
  rcases ab with ⟨a,b⟩
  rcases r with ⟨B,p,σ,e₀,ea,ez,ep⟩
  obtain ⟨v,run,clean,attr',ha,hb,hB,hp,hσ,h₀,hea,hez,hep⟩ :=
    parse_law par (a,b) (B,p,σ,e₀,ea,ez,ep) attr
  obtain ⟨o,computed,attr'',a',B',p',z',vB,va,vz,vp⟩ :=
    arithmetic_law par hbits v clean a b ea ez B e₀ p σ ep ha hb hB hp hσ h₀ hea hez hep
  rw [evaluate,law_seq,run,PMF.pure_bind,law_seq,computed,PMF.pure_bind,law_prog,
    Tape.Prog.law_eq_run_of_coinFree _ pack_cert.2,pack_run,attr'',attr']
  simp only [order,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,
    a',B',p',z',vB,va,vz,vp,ha,hB,hp]
  unfold virtualRows
  dsimp only [inst5Enc,pubEnc,FixedEnc.prod]
  simp only [List.append_assoc]
  rfl

private noncomputable def prepare :=
  (liftP (by decide : 5 ≤ 632) (sample par (sampler m (predicateBound S n)))).seq
    (liftP (by decide : 80 ≤ 632) (evaluate par))

private theorem prepare_law (ab : kRow × kRow) (x : Growing.Attribute n) :
    (prepare S t).law (io2 (R := 632) (true :: (i₃).enc ab) (Growing.encAttribute n x) []) =
      (normalRows S t ab).map fun i => io2 (R := 632) (true :: (i₅).enc i) (Growing.encAttribute n x) [] := by
  rw [prepare,law_seq,draw_law,PMF.bind_map,← virtualRows_law,PMF.map_comp,← PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext r
  let attr := Growing.encAttribute n x
  let input := (true :: (i₃).enc ab) ++ (fieldCodec par).enc r
  change (liftP _ (evaluate par)).law (ioS (R := 632) input attr []) = _
  have evaluated : (evaluate par).law (ioS (R := 80) input attr []) =
      PMF.pure (ioS (R := 80) (true :: (i₅).enc (virtualRows S t ab r)) attr []) :=
    evaluate_law S t ab r attr
  rw [law_liftP,evaluated,PMF.pure_map]
  exact congrArg PMF.pure (embedF_ioS _ input attr _ attr [])

noncomputable def selection := (prepare S t).seq (Five.selection S t)

private theorem parse_resources :
    RowBlock 20 (fun t => parse (config (parameterIndex S (t+1)) (predicateBound S (t+1)))) := by
  have hn := (ring_upper S).succIndex
  have hk := (width_upper S).succIndex
  have hd := (digits_upper S).succIndex
  have hc : PolyCost (fun t => (config (parameterIndex S (t+1)) (predicateBound S (t+1))).d) 6 :=
    (columns_upper S).succIndex
  let w := hn.mul hk
  let small := (PolyCost.const 1).mul (((PolyCost.const 2).mul hd).mul w)
  let wide := (PolyCost.const 1).mul (hc.mul w)
  have off (field : ℕ) : PolyCost (fun t => offset
      (config (parameterIndex S (t+1)) (predicateBound S (t+1))) field + 1) 12 := by
    let total := small.add (small.add (wide.add (w.add (w.add (wide.add
      (small.add (small.add (w.add (PolyCost.const 0)))))))))
    apply (total.add (PolyCost.const 1)).mono
    intro t
    apply Nat.add_le_add_right
    unfold offset
    have takeLe (xs : List ℕ) : (xs.take field).sum ≤ xs.sum := by
      calc
        _ ≤ (xs.take field).sum + (xs.drop field).sum := Nat.le_add_right ..
        _ = _ := by rw [← List.sum_append,List.take_append_drop]
    apply (takeLe _).trans
    simp only [List.sum_cons,List.sum_nil,fencLen,Algo.len_fin,Algo.len_col]
    exact Nat.le_refl _
  simp only [parse,fencLen,Algo.len_fin,Algo.len_col]
  repeat' first
    | with_reducible apply RowBlock.seq
    | with_reducible apply RowBlock.embed (j := 2) _ (by decide +kernel)
    | with_reducible apply RowBlock.get
    | exact off _ | exact small | exact wide | exact w

private theorem pack_resources : RowBlock 20 (fun _ : ℕ => XProg.prog pack) := by
  have allTapes : RowBlock 82 (fun _ : ℕ => XProg.prog pack) := by
    apply RowBlock.progSeq (RowBlock.straight (fun _ => setTapes_loopFree ..) (PolyCost.const _))
    apply RowBlock.progSeq (RowBlock.appendList (by decide) (by decide) (by decide) _ (by decide))
    exact RowBlock.straight (fun _ => setTapes_loopFree ..) (PolyCost.const _)
  refine ⟨allTapes.size,?_⟩
  intro cap e hc
  obtain ⟨M,T,a,b,hm,ht,up,run⟩ := allTapes.run hc
  refine ⟨M,T,a,b,hm,ht,up,fun t l fit => ?_⟩
  have bound : l ≤ zv 82 (cap t) := fun i => by simpa [zv,i.isLt] using (fit i).trans (zv_le 20 (cap t) i)
  have h := run t l bound
  refine ⟨h.1,fun i => ?_⟩
  by_cases active : i.val < 20
  · simpa [zv,active] using (h.2 i).trans (zv_le 82 (M t) i)
  · have h0 : i ≠ 0 := by intro e; subst i; contradiction
    have h1 : i ≠ 1 := by intro e; subst i; contradiction
    change (Tape.Prog.lenBoundT (setTapes _ _) _ i) ≤ _
    simp [setTapes_lengths,zv,active,h0,h1]

theorem selection_resources : RowStage 20 634 (selection S) := by
  apply RowStage.seq (j := 20) _ (Five.selection_resources S)
  apply RowBlock.seq
  · exact RowBlock.embed _ (fun i => iff_of_true (by change i.val < 20; omega) i.isLt)
      (RowBlock.sampler (sample_size S) (sample_polynomial S) (fun _ => sample_resources _ _))
  apply RowBlock.embed (j := 20) _ (fun _ => Iff.rfl)
  exact (parse_resources S).seq ((arithmetic_resources S).seq pack_resources)

theorem selection_wf : (selection S t).WF :=
  ⟨⟨wf_liftP _ (sample_wf ..),wf_liftP _ (evaluate_wf ..)⟩,Five.selection_wf ..⟩

theorem selection_law : SelectsRows S t .realThree (selection S t) :=
  selects_of_normalRows S t _ (prepare_law S t)

theorem ideal_selection_law :
    SelectsRows S t .idealThree ((selection S t).seq (refreshCiphertext S t)) :=
  selects_ideal_of_three S t (selection_law S t)

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Three

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Tape PE.BranchingProgram PE.Generic Family

set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

/-- Clear the fair-bit sampler's counter tapes before returning to the oracle handler.
The loop clock bounds intermediate counter lengths even when the final counter is empty. -/
private def releaseScratch : Tape.Prog 634 :=
  setTapes (fun _ => []) ((List.finRange 634).filter (· != 0))

private theorem release_law (w : List Bool) :
    releaseScratch.law (io2 (R := 632) w [] []) = PMF.pure (io2 w [] []) := by
  rw [Tape.Prog.law_eq_run_of_coinFree _ (show releaseScratch.CoinFree from setTapes_det ..)]
  apply congrArg PMF.pure
  funext i
  by_cases h : i = 0
  · subst i; simp [releaseScratch,setTapes_run]
  · have hi : i.val ≠ 0 := fun e => h (Fin.ext e)
    simp [releaseScratch,setTapes_run,io2,h,hi]

/-- The executable selection component of each registered row experiment. -/
noncomputable def rowSelector (S t : ℕ) : Step → XProg 634
  | .realThree => Three.selection S t
  | .realFive => Five.selection S t
  | .idealThree => ((Three.selection S t).seq (refreshCiphertext S t)).seq (.prog releaseScratch)

/-- The ideal row additionally replaces its ciphertext using the same fair-bit
sampler as Setup. The prefix projection and sampler accept arbitrary polynomial capacity. -/
private theorem refresh_resources (S : ℕ) (hS : 0 < S) :
    RowBlock 634 (refreshCiphertext S) := by
  let K t := RingBTVW.Prog.fixLen (Encryption.ciphertextCodec (digit_capacity (parameterIndex S (t+1)))
    (config (parameterIndex S (t+1)) (predicateBound S (t+1))) (t+1))
  have hk : PolyCost K 17 := (joint_width_degree S hS).succIndex.mono fun _ => Nat.le_add_left ..
  have hp := selected_prefix_degree S hS
  have sz : PolyCost (fun t => (RingBTVW.Prog.coinsF (K t)).size) 23 :=
    (refresh_size S hS).mono fun _ => Nat.le_add_left ..
  unfold refreshCiphertext
  apply RowBlock.seq
  · apply RowBlock.embed (j := 3) _ (fun i => iff_of_true (by change i.val < 634; omega) i.isLt)
    apply RowBlock.straight (p := fun t => readPublic (RingBTVW.Prog.fixLen (selectedPrefix S t))) (fun _ => ⟨Tape.Prog.loopFree_moveFront ..,trivial,trivial⟩)
    simpa [readPublic,Tape.Prog.pcount,Nat.add_assoc] using ((PolyCost.const 3).mul hp).add (PolyCost.const 3)
  · apply RowBlock.embed (j := 7) _ (fun i => iff_of_true (by change i.val < 634; omega) i.isLt)
    exact RowBlock.sampler sz (PolynomialSampler.coins.count hk) (fun _ => RingBTVW.Prog.atbb_coinsF _)

theorem rowSelector_resources (S : ℕ) (hS : 0 < S) (j : Step) :
    RowStage 20 634 (fun t => rowSelector S t j) := by
  cases j with
  | realFive => exact Five.selection_resources S
  | realThree => exact Three.selection_resources S
  | idealThree =>
    apply RowStage.seq ((Three.selection_resources S).seq (refresh_resources S hS))
    exact RowBlock.straight (fun _ => setTapes_loopFree ..) (PolyCost.const _)

theorem rowSelector_wf (S t : ℕ) (j : Step) : (rowSelector S t j).WF := by
  have h : releaseScratch.WF := setTapes_wf _ _
  cases j with
  | realThree => exact Three.selection_wf S t
  | realFive => exact Five.selection_wf S t
  | idealThree => exact ⟨⟨Three.selection_wf S t,refresh_wf S t⟩,h⟩

theorem rowSelector_law (S t : ℕ) (j : Step) : SelectsRows S t j (rowSelector S t j) := by
  cases j with
  | realThree => exact Three.selection_law S t
  | realFive => exact Five.selection_law S t
  | idealThree =>
    intro z x
    erw [rowSelector,XProg.law_seq,Three.ideal_selection_law S t z x,PMF.bind_map,← PMF.bind_pure_comp]
    exact congrArg (PMF.bind _) (funext fun v => release_law _)

noncomputable def rowComponents (S t : ℕ) (hS : 0 < S) (j : Step)
    (z : Rows S (t+1) j × Rows S (t+1) j) :=
  selectedComps S t hS j (rowSelector S t j) (rowSelector_wf S t j) (rowSelector_law S t j) z

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
