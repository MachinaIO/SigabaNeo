import PE.Impl.ExpLUT.Asymptotic.EncTemplateCost
import PE.Impl.ExpLUT.Prog.EncTightInit

namespace AdvancedEncryption.ExpLUT.Asymptotic.TemplateCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog
open SigabaNeo.Lattices.Algo.NegaG AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.EncW

private abbrev a := coreTape ∘ autSlot
private abbrev t := coreTape ∘ tailSlot

private def budget (M K : ℕ) (i : Fin 326) : ℕ :=
  if i = t 35 then min M 16 else
  if i = a 10 ∨ i = t 25 then min M K else
  if i = a 19 ∨ i = t 34 then min M (4*K) else M

private theorem cap (M K : ℕ) (i : Fin 326) : budget M K i ≤ M := by
  unfold budget; split_ifs <;> simp

private theorem fixed {p : Tape.Prog 326} {m w : ℕ → ℕ}
    (h1 : p.Preserves (a 10)) (h2 : p.Preserves (a 19))
    (h3 : p.Preserves (t 25)) (h4 : p.Preserves (t 34)) (h5 : p.Preserves (t 35)) :
    Fixed (fun n => budget (m n) (w n)) m p := by
  intro n i h
  change budget (m n) (w n) i < m n at h
  unfold budget at h
  split_ifs at h with ht hw he
  · subst i; exact h5
  · rcases hw with rfl | rfl <;> assumption
  · rcases he with rfl | rfl <;> assumption
  · exact (Nat.lt_irrefl _ h).elim

private theorem initialized (D : Dims) (l : Fin 326 → ℕ) (M : ℕ)
    (hm : ∀ i, lenBoundT (encInitP D) l i ≤ M) :
    lenBoundT (encInitP D) l ≤ budget M D.K := by
  have small := lenBoundT_encInitP_count D l
  have templates :
      lenBoundT (encInitP D) l (a 10) = D.K ∧ lenBoundT (encInitP D) l (a 19) = 4*D.K ∧
      lenBoundT (encInitP D) l (t 25) = D.K ∧ lenBoundT (encInitP D) l (t 34) = 4*D.K := by
    unfold encInitP encInitOps
    rw [lenBoundT_initProgram_append]
    generalize lenBoundT (initProgram (publicInitOps D ++ coinInitOps D)) l = z
    simp only [templateInitOps,finRange8,zeroInit,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,initProgram,InitOp.program,lenBoundT_seq_enc,lenBoundT_copy_self,
      lenBoundT_putW,List.length_replicate]
    norm_num [a,t,coreTape,autSlot,bSlot,helperSlot,tailSlot,phaseSlot,Function.update]
    all_goals omega
  intro i
  unfold budget
  split_ifs with h1 h2 h3
  · subst i; exact le_min (hm _) small.le
  · rcases h2 with rfl | rfl
    · exact le_min (hm _) templates.1.le
    · exact le_min (hm _) templates.2.2.1.le
  · rcases h3 with rfl | rfl
    · exact le_min (hm _) templates.2.1.le
    · exact le_min (hm _) templates.2.2.2.le
  · exact hm i

private abbrev V (m : ℕ → ℕ) (n : ℕ) := budget (m n) (dims n).K

private theorem width : PolyCost (fun n => (dims n).K) 1 :=
  ⟨65536,fun n => by simp [dims,modulusBits]⟩

private theorem aut {m} (hm : PolyCost m 6) : Phase (V m) (fun _ => map a autBlkP) := by
  apply automorphism a (coreTape_inj.comp autSlot_inj) hm width (fun n i => cap (m n) (dims n).K i)
  · intro n; change min (m n) _ ≤ _; exact min_le_right ..
  · intro n; change min (m n) _ ≤ _; exact min_le_right ..
  apply fixed <;> exact preserves_of_preservesB (by decide +kernel)

private theorem cin {m} (hm : PolyCost m 6) : Phase (V m) (fun _ => map t cinBody) := by
  apply attributeClock t (coreTape_inj.comp tailSlot_inj) hm width (fun n i => cap (m n) (dims n).K i)
  · intro n; change min (m n) _ ≤ _; exact min_le_right ..
  · intro n; change min (m n) _ ≤ _; exact min_le_right ..
  apply fixed <;> exact preserves_of_preservesB (by decide +kernel)

private theorem put {m : ℕ → ℕ} (hm : PolyCost m 6) (i : Fin 326) (word : List Bool)
    (hi : ∀ n, word.length ≤ V m n i) : Phase (V m) (fun _ => putW i word) := by
  have len := PolyCost.const (word.length+1)
  have time := len.mul (((PolyCost.const 2).mul (hm.add len)).add (.const 5))
  refine ⟨_,time.weaken (by decide),fun n l hl => ⟨?_,?_⟩⟩
  · have h := timeBoundT_le_pcount _ (loopFree_putW i word) l
      (fun j => (hl j).trans (cap (m n) _ j))
    simpa only [pcount_putW] using h
  · rw [lenBoundT_putW]
    intro j; by_cases h : j = i
    · simpa [h] using hi n
    · simpa [Function.update_of_ne h] using hl j

private theorem rounds {k} (u : Fin k → Fin 326) (i j : Fin k) (p : Tape.Prog k)
    (m : ℕ → ℕ) (hm : PolyCost m 6) (hM : ∀ n, 2^22 ≤ m n)
    (hi : ∀ n, V m n (u i) = m n) (hj : ∀ n, V m n (u j) = m n)
    (body : Phase (V m) (fun _ => map u p)) (s : ℕ) (hs : s ≤ 22)
    (clears : Phase (V m) (fun _ => map u (clr i ⨾ clr j))) :
    Phase (V m) (fun n => map u (putW i (List.replicate (2^s) false) ⨾
      putW j (List.replicate (2^(dims n).b-2^s) false) ⨾ p ⨾ clr i ⨾ clr j)) := by
  simp only [show ∀ n,(dims n).b = 22 from fun _ => rfl, map_seq_enc,map_putW_enc] at *
  apply seq _ (seq _ (seq body clears))
  · apply put hm; intro n; rw [hi,List.length_replicate]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans (hM n)
  · apply put hm; intro n; rw [hj,List.length_replicate]; exact (Nat.sub_le ..).trans (hM n)

private theorem auts {m} (hm : PolyCost m 6) (hM : ∀ n, 2^22 ≤ m n)
    (s r : ℕ) (hs : s+r ≤ 22) :
    Phase (V m) (fun n => map a (autBlocksP (dims n) s r)) := by
  induction r generalizing s with
  | zero =>
    apply fast (cp 0 0) a rfl (by decide) hm (fun n i => cap (m n) (dims n).K i)
    apply fixed <;> exact preserves_of_preservesB (by decide +kernel)
  | succ r ih =>
    apply seq _ (ih (s+1) (by omega))
    apply rounds a 7 8 autBlkP m hm hM (fun _ => rfl) (fun _ => rfl) (aut hm) s (by omega)
    apply fast _ a (show (clr 7 ⨾ clr 8 : Tape.Prog 85).NoGrow from rfl) (by decide) hm (fun n i => cap (m n) (dims n).K i)
    apply fixed <;> exact preserves_of_preservesB (by decide +kernel)

private theorem helpers {m} (hm : PolyCost m 6) (hM : ∀ n, 2^22 ≤ m n)
    (s r : ℕ) (hs : s+r ≤ 22) :
    Phase (V m) (fun n => map (coreTape ∘ helperSlot) (helperPairsP (dims n) s r)) := by
  let u := coreTape ∘ helperSlot
  have untouched (p : Tape.Prog 69) : Fixed (V m) m (map u p) := by
    apply fixed <;> exact preserves_map_of_not_mem (by decide +kernel) p
  induction r generalizing s with
  | zero => exact fast (cp 0 0) u rfl (by decide) hm (fun n i => cap (m n) (dims n).K i) (untouched _)
  | succ r ih =>
    apply seq _ (ih (s+1) (by omega))
    apply rounds u 5 6 hBlkP m hm hM (fun _ => rfl) (fun _ => rfl)
      (fast hBlkP u rfl (by decide +kernel) hm (fun n i => cap (m n) (dims n).K i) (untouched _)) s (by omega)
    exact fast (clr 5 ⨾ clr 6) u rfl (by decide) hm (fun n i => cap (m n) (dims n).K i) (untouched _)

private theorem tail {m} (hm : PolyCost m 6) : Phase (V m) (fun _ => map t tailP) := by
  have F (p : Tape.Prog 104) (h : ∀ j, j = 25 ∨ j = 34 ∨ j = 35 → p.Preserves j) :
      Fixed (V m) m (map t p) := by
    apply fixed
    · exact preserves_map_of_not_mem (by decide +kernel) p
    · exact preserves_map_of_not_mem (by decide +kernel) p
    all_goals exact (preserves_map (coreTape_inj.comp tailSlot_inj) _ p).mpr (h _ (by simp))
  have loop16 (p : Tape.Prog 104) (hp : Phase (V m) (fun _ => map t p)) :
      Phase (V m) (fun _ => map t (forN 39 35 p)) := by
    apply fixedCount (t 39) (t 35) (map t p) hm (fun n i => cap (m n) (dims n).K i) _ _ hp
    · intro n; change min (m n) 16 ≤ _; exact min_le_right ..
    · intro n; change min (m n) 16 ≤ m n; exact min_le_left ..
  apply seq _ (seq (loop16 cinBody (cin hm)) _)
  · apply loop16 (map tCb1 cbP)
    apply fast _ t (show (map tCb1 cbP).NoGrow from rfl) (by decide +kernel) hm (fun n i => cap (m n) (dims n).K i)
    apply F; rintro _ (rfl|rfl|rfl) <;> exact preserves_of_preservesB (by decide +kernel)
  · apply fast (.seq c0P cmP) t rfl (by decide +kernel) hm (fun n i => cap (m n) (dims n).K i)
    apply F; rintro _ (rfl|rfl|rfl) <;> exact preserves_of_preservesB (by decide +kernel)

/-- Cost of the four compiled encryption phases after the actual initializer has run. -/
theorem core {m} (hm : PolyCost m 6) (hM : ∀ n, 2^22 ≤ m n) :
    ∃ f : ℕ → ℕ, PolyCost f 42 ∧ ∀ n l,
      (∀ i, lenBoundT (encInitP (dims n)) l i ≤ m n) →
      timeBoundT (map coreTape (encCoreP (dims n))) (lenBoundT (encInitP (dims n)) l) ≤ f n ∧
      ∀ i, lenBoundT (map coreTape (encCoreP (dims n))) (lenBoundT (encInitP (dims n)) l) i ≤ m n := by
  let u := coreTape ∘ bSlot
  have first : Phase (V m) (fun _ => map u mrowP) := by
    apply fast mrowP u rfl (by decide +kernel) hm (fun n i => cap (m n) (dims n).K i)
    apply fixed <;> exact preserves_map_of_not_mem (by decide +kernel) mrowP
  have total := seq first (seq (helpers hm hM 0 22 (by decide)) (seq (auts hm hM 0 22 (by decide)) (tail hm)))
  obtain ⟨f,hf,bound⟩ := total
  refine ⟨f,hf,fun n l h => ?_⟩
  have ok := bound n _ (initialized (dims n) l (m n) h)
  simp only [encCoreP,map_seq_enc,map_map_enc,show ∀ n,(dims n).b = 22 from fun _ => rfl]
  exact ⟨ok.1,fun i => (ok.2 i).trans (cap ..)⟩

end AdvancedEncryption.ExpLUT.Asymptotic.TemplateCost
