import PE.Impl.ExpLUT.Asymptotic.EncRowSweep

/-! The public loader supplies the short counters used by the first matrix row. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym
open SigabaNeo.Tape.Prog.SpecT SigabaNeo.Lattices.Algo.NegaG
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.EncW
open AdvancedEncryption.ExpLUT.Prog.EncTight

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

theorem rowBox (n M : ℕ) (v : Fin 321 → ℕ) (i : Fin 66) :
    min M (initB (encInitOps (dims n)) v (bSlot i)) ≤ bnd (inputs M n) σME i := by
  by_cases h : i.val < 14
  · obtain ⟨j,hj⟩ : ∃ j : Fin 14, i = Fin.castLE (by decide : 14 ≤ 66) j := ⟨⟨i.val,h⟩,rfl⟩
    subst i
    fin_cases j
    all_goals first
      | (simpa [inputs,bnd,σME,aGet,pTop,pEval,mEval] using min_le_left M _)
      | (apply le_trans (min_le_right M _)
         simp only [encInitOps,publicInitOps,coinInitOps,templateInitOps,finRange8,zeroInit,
           List.map_cons,List.map_nil,List.cons_append,List.nil_append,initB,List.length_replicate]
         norm_num [inputs,bnd,σME,aGet,pTop,pNK,pN,pK,mo,pEval,mEval,bSlot,helperSlot,autSlot,
           tailSlot,phaseSlot,Function.update,BCol,Wb,len_sum,len_fin]
         all_goals first | ring_nf; omega | omega)
  · have tail : ∀ j : Fin 66, 14 ≤ j.val → aGet σME j.val = pTop := by decide +kernel
    simp only [bnd,tail i (by omega)]
    simpa [inputs,pEval,mEval,pTop] using min_le_left M _

/-- The charged clock of the row on the output of the actual loader. -/
theorem initialized_row_clock {m : ℕ → ℕ} (hm : PolyCost m 6) (l : ℕ → Fin 326 → ℕ)
    (hl : ∀ n i, l n i ≤ m n) :
    PolyCost (fun n => timeBoundT (map (coreTape ∘ bSlot) mrowP)
      (lenBoundT (encInitP (dims n)) (l n))) 18 := by
  let M n := max (m n) (((encInitOps (dims n)).map InitOp.cost).sum)
  have hM : PolyCost M 6 := PolyCost.max (f := m) hm initializer_length_degree
  have bounds n := initB_spec (M n) (encInitOps (dims n)) (fun op h => by
    have := initOp_cost_le_sum op _ h
    have hsum : ((encInitOps (dims n)).map InitOp.cost).sum ≤ M n := le_max_right ..
    omega) (l n) (fun _ => M n) (fun i => (hl n i).trans (le_max_left ..))
      (fun i => (hl n _).trans (le_max_left ..))
  exact row_clock _ (coreTape_inj.comp bSlot_inj) hM _
    (fun n i => (le_min ((bounds n).2.1 _) ((bounds n).1 _)).trans (rowBox n _ _ i))
    (fun n => (bounds n).2.1)

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
