import PE.RingBTVW.LayerRowFiveTail

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices
open RingBTVW.Prog Family Fresh PE.BranchingProgram Matrix Cslib Cslib.Probability

set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

private def tailBank : Fin 82 ↪ Fin 634 where
  toFun j := ⟨400+j.val,by omega⟩
  inj' := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega

private def cleanBank := setTapes (fun _ : Fin 82 => []) ((List.finRange 82).filter (· != 0))

/-- The selected state consists of the public key, simulation witness and base ciphertext. -/
private def fieldOrder : List (Fin 634) := [402,405,332,418,510,126,9,408,12,413]

private def packSelected : Tape.Prog 634 :=
  (setTapes (fun _ => []) [0,511,512]).seq ((Tape.Prog.appL 0 511 512 fieldOrder).seq
    (setTapes (fun _ => []) ((List.finRange 634).filter (· != 0))))

private theorem packSelected_cert : packSelected.WF ∧ packSelected.CoinFree :=
  Tape.Prog.wf_coinFree_seq ⟨setTapes_wf ..,setTapes_det ..⟩
    (Tape.Prog.wf_coinFree_seq ⟨Tape.Prog.wf_appL (by decide) (by decide) _,Tape.Prog.coinFree_appL ..⟩
      ⟨setTapes_wf ..,setTapes_det ..⟩)

private theorem packSelected_run (s : Store 634) :
    packSelected.run s = io2 (R := 632) ((fieldOrder.map s).flatten) [] [] := by
  rw [packSelected,Tape.Prog.run_seq,Tape.Prog.run_seq,Tape.Prog.run_appL (by decide) (by decide) (by decide)]
  · funext i
    by_cases h : i = 0
    · subst i
      simp [setTapes_run,io2,fieldOrder]
    · have hn : i.val ≠ 0 := fun e => h (Fin.ext e)
      simp [setTapes_run,io2,h,hn]
  · simp [setTapes_run]
  · simp [setTapes_run]
  · simp [fieldOrder]

variable {N K k : ℕ} (c : Conf N K k)

private def finish := (XProg.prog (.prim (.copy 400 0)) : XProg 634).seq
  ((frame tailBank ((XProg.prog cleanBank).seq (tailProgram c))).seq (.prog packSelected))

private theorem finish_wf : (finish c).WF :=
  ⟨trivial,⟨setTapes_wf ..,tailProgram_wf ..⟩,packSelected_cert.1⟩

variable (S t : ℕ)
local notation "a" => t+1
local notation "m" => parameterIndex S (t+1)
local notation "par" => config m (predicateBound S (t+1))
local notation "hbits" => digit_capacity m
local notation "ρ" => Pub (Fin (Conf.d par)) (Rg (degree m) (modulusBits m)) (digits m)

private theorem packFields (pk : MPK (ringAt m a) (Fin (Conf.d par)) (TrapCol (digits m)))
    (ct : Ciphertext (ringAt m a) (Fin (Conf.d par)) (TrapCol (digits m))) (w : KeyWitness S t) :
    (matEnc (N := degree m) (K := modulusBits m) (Fin 1) (Fin (Conf.d par))).enc pk.B₀ ++
    ((matEnc (N := degree m) (K := modulusBits m) (Fin 1) (TrapCol (digits m))).enc pk.B₁ ++
    ((Encryption.errorCodec (N := degree m) hbits a).enc pk.Bj ++
    ((ringEnc (degree m) (modulusBits m)).enc pk.p ++ ((witnessCodec S t).enc w ++
    ((FixedEnc.fun (α := Input a) (matEnc (N := degree m) (K := modulusBits m)
      (Fin 2) (Fresh.Col (digits m)))).enc ct.Ψ ++
    ((matEnc (N := degree m) (K := modulusBits m) (Fin 1) (Fin (Conf.d par))).enc ct.c₀ ++
    ((matEnc (N := degree m) (K := modulusBits m) (Fin 1) (TrapCol (digits m))).enc ct.c₁ ++
    ((Encryption.errorCodec (N := degree m) hbits a).enc ct.cj ++
      (ringEnc (degree m) (modulusBits m)).enc ct.κ)))))))) =
      (selectedCodec S t).enc ((pk,ct),w) := by
  change _ = (((publicCodec a hbits par).enc pk ++ (witnessCodec S t).enc w) ++
    (Encryption.ciphertextCodec hbits par a).enc ct)
  simp only [publicCodec,Encryption.ciphertextCodec,Encryption.errorCodec,FixedEnc.comap,FixedEnc.prod,
    List.append_assoc]

noncomputable def evaluator := (rowProgram hbits par a).seq (finish par)

theorem evaluator_wf : (evaluator S t).WF := ⟨rowProgram_wf ..,finish_wf ..⟩

/-- The real fifth row selection actually used by the joint-view challenger. -/
noncomputable def selection := (liftP (by decide : 5 ≤ 632) (sample par a)).seq (evaluator S t)

/-- Bound the physical sampler, GSW row computation, tail computation and final
serialization together for all polynomial input widths on the first twenty tapes. -/
theorem selection_resources : RowStage 20 634 (selection S) := by
  apply RowStage.seq (j := 20)
  · exact RowBlock.embed _ (fun i => iff_of_true (by change i.val < 20; omega) i.isLt)
      (RowBlock.sampler (sample_size S) (sample_polynomial S) (fun _ => sample_resources _ _))
  apply RowStage.seq (rowProgram_resources S)
  apply RowBlock.seq (RowBlock.copy _ _ (by decide))
  apply RowBlock.seq
  · apply RowBlock.embed (j := 82) tailBank (fun i => iff_of_true (tailBank i).isLt i.isLt)
    apply RowBlock.after_clear (j := 20) _ (tailProgram_resources S)
    intro i hi
    have nz : i ≠ 0 := by intro e; subst i; contradiction
    simp [nz]
  apply RowBlock.progSeq (RowBlock.straight (fun _ => setTapes_loopFree ..) (PolyCost.const _))
  apply RowBlock.progSeq (RowBlock.appendList (by decide) (by decide) (by decide) _ (by decide))
  exact RowBlock.straight (fun _ => setTapes_loopFree ..) (PolyCost.const _)

theorem selection_wf : (selection S t).WF := ⟨wf_liftP _ (sample_wf ..),evaluator_wf ..⟩

theorem evaluator_law (i : ρ × ρ) (x : Growing.Attribute a) (r : CoinFields par a)
    (mem : r ∈ (coins hbits par a).support) :
    (evaluator S t).law (io2 (R := 632) ((true :: (inst5Enc (N := degree m) (K := modulusBits m)
      (k := digits m) (Conf.d par)).enc i) ++ (coinsCodec hbits par a).enc r) (Growing.encAttribute a x) []) =
      PMF.pure (io2 (R := 632) ((selectedCodec S t).enc (fiveOutput S t i x r.1 r.2.1 r.2.2.1 r.2.2.2)) [] []) := by
  obtain ⟨s,run,raw,c0,bj,psi,cj,w⟩ := rowProgram_law S t i x r mem
  let v := Function.update s 400 (s 0)
  let u := cleanBank.run (v ∘ tailBank)
  have init (j : Fin 82) : u j = if j = 0 then s 0 else [] := by
    simp [u,cleanBank,setTapes_run,v,tailBank]
    split_ifs <;> simp_all
  obtain ⟨o,law,b0,b1,p,c1,kap⟩ := tailProgram_law par (Nat.two_pow_pos _) (Nat.two_pow_pos _) i r.1
    ((tailCodec hbits par a).enc r.2) u (by intro j hj; rw [init,ite_eq_right]; intro e; subst j; contradiction)
    (by rw [init,ite_eq_left rfl,raw]; rfl)
  let allFields := embedF tailBank v o
  have complete : (frame tailBank ((XProg.prog cleanBank).seq (tailProgram par))).law ((Prim.copy 400 0).apply s) =
      PMF.pure allFields := by
    rw [law_frame,law_seq,law_prog,Tape.Prog.law_eq_run_of_coinFree _ (show cleanBank.CoinFree from setTapes_det ..),PMF.pure_bind]
    change ((tailProgram par).law u).map _ = _
    rw [law,PMF.pure_map]
    rfl
  have keep (j : Fin 634) (outside : j.val < 400 ∨ 482 ≤ j.val) : allFields j = s j := by
    change embedF tailBank v o j = _
    rw [outside_frame]
    · exact Function.update_of_ne (by intro e; subst j; rcases outside with h | h <;> contradiction) _ _
    · intro q eq
      have := congrArg Fin.val eq
      dsimp [tailBank] at this
      omega
  have packed : (fieldOrder.map allFields).flatten = (selectedCodec S t).enc
      (fiveOutput S t i x r.1 r.2.1 r.2.2.1 r.2.2.2) := by
    have on (j : Fin 82) : allFields (tailBank j) = o j := embedF_apply_self ..
    have f0 : allFields 402 = _ := (on 2).trans b0
    have f1 : allFields 405 = _ := (on 5).trans b1
    have fp : allFields 418 = _ := (on 18).trans p
    have fc : allFields 408 = _ := (on 8).trans c1
    have fk : allFields 413 = _ := (on 13).trans kap
    simp only [fieldOrder,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [f0,f1,fp,fc,fk,keep 332 (by decide),keep 510 (by decide),keep 126 (by decide),
      keep 9 (by decide),keep 12 (by decide),bj,w,psi,c0,cj]
    let z := fiveOutput S t i x r.1 r.2.1 r.2.2.1 r.2.2.2
    apply Eq.trans _ (packFields S t z.1.1 z.1.2 z.2)
    dsimp only [z,fiveOutput,trapRowE]
    simp only [add_zero]
    iterate 9
      refine congrArg₂ (fun xs ys : List Bool => xs ++ ys) ?_ ?_
      rotate_left
    all_goals first | rfl | (apply congrArg (matEnc (N := degree m) (K := modulusBits m) (Fin 1) (TrapCol (digits m))).enc
                             ext j col
                             rcases col with col | col | col <;> rfl)
  change (evaluator S t).law (io2 (R := 632) ((true :: (inst5Enc (N := degree m) (K := modulusBits m)
    (k := digits m) (Conf.d par)).enc i) ++ (coinsCodec hbits par a).enc r) (Growing.encAttribute a x) []) = _
  rw [evaluator,law_seq,run,PMF.pure_bind,finish,law_seq,XProg.law_prim,PMF.pure_bind,
    law_seq,complete,PMF.pure_bind,law_prog,Tape.Prog.law_eq_run_of_coinFree _ packSelected_cert.2,
    packSelected_run,packed]

/-- Selection on an already encoded normal-form instance, including virtual rows
produced inside another hybrid's challenger. -/
theorem selection_on_instance (i : ρ × ρ) (x : Growing.Attribute a) :
    (selection S t).law (io2 (R := 632) (true :: (inst5Enc (N := degree m) (K := modulusBits m)
      (k := digits m) (Conf.d par)).enc i) (Growing.encAttribute a x) []) =
      (selectFive S t i x).map (fun v => io2 (R := 632) ((selectedCodec S t).enc v) [] []) := by
  have : NeZero (Conf.d par) := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
  rw [selection,XProg.law_seq,draw_law hbits par a (Nat.two_pow_pos _) (Nat.two_pow_pos _),PMF.bind_map]
  let output := Function.uncurry (fun u => Function.uncurry (fun w => Function.uncurry (fiveOutput S t i x u w)))
  have joint : selectFive S t i x = (coins hbits par a).map output := by
    unfold selectFive coins
    simp only [Cslib.Probability.PMF.monad_bind_eq_bind,Cslib.Probability.PMF.monad_pure_eq_pure,
      PMF.map_bind,PMF.map_comp,bind_pure_eq_map]
    rfl
  rw [joint,PMF.map_comp,← PMF.bind_pure_comp]
  exact PMF.bind_congr_on_support _ _ _ (fun r hr => evaluator_law S t i x r hr)

theorem selection_law : SelectsRows S t .realFive (selection S t) :=
  selects_of_evaluator S t _ (evaluator_law S t)

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Five
