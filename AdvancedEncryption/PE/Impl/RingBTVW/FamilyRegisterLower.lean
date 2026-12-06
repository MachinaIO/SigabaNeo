import PE.Impl.RingBTVW.FamilyCostLower
import PE.Impl.RingBTVW.RegisterRunFloor
import SigabaNeoStd.Machines.Prog.FirstRoundLower
/-! The key-generation evaluator loads seven tape lengths sufficient to force its nested copy loops. -/
namespace AdvancedEncryption.RingBTVW.Family.Register
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg
open SigabaNeo.Tape.ValVM SigabaNeo.Lattices
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.WB2
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem positiveCap (w : ℕ) (hw : 1 ≤ w) (l : Fin 5 → ℕ) :
    1 ≤ XProg.lenBoundT (XProg.capN w) l 0 := by
  let s : Store 5 := fun _ => []
  let z := XProg.lenBoundT (natP (3:Fin 5) 2 w) l
  have m : Function.update s 3 (List.replicate w false) ∈ ((natP (3:Fin 5) 2 w).law s).support := by
    rw [law_natP (by decide) w s rfl]; simp
  have h := (natP (3:Fin 5) 2 w).lenBoundT_spec l s (fun _ => Nat.zero_le _) _ m 3
  have hw' : w ≤ z 3 := by simpa only [Function.update_self,List.length_replicate] using h
  let b := Function.update z (4:Fin 5) (z 3)
  have cnt : 1 ≤ b 4 := by simpa [b] using hw.trans hw'
  have round := le_iterSupT (Prog.loopStepT 4 Prog.capBody) cnt b 1
  have inner : 1 ≤ (Prog.loopStepT 4 Prog.capBody) b 1 := by
    simp [Prog.loopStepT,Prog.capBody,Prog.lenBoundT,Prim.lenT,SigabaNeo.Tape.tailB,
      Prog.nop,Function.update_apply]
  change 1 ≤ Prog.lenBoundT Prog.capLoop z 0
  have hloop : 1 ≤ Prog.lenBoundT (.loop 4 Prog.capBody) b 1 :=
    by rw [Prog.lenBoundT_loop]; exact inner.trans (by simpa only [Function.iterate_one] using round)
  simpa [Prog.capLoop,Prog.forN,Prog.lenBoundT,Prim.lenT,Function.update_apply,b] using hloop

theorem preserve_templates {j} (c i : Fin j) (hc : c ≠ i) :
    ∀ ts : List (Fin j × ℕ), i ∉ ts.map Prod.fst → (tmplP c ts).Preserves i
  | [], _ => by simpa [tmplP,XProg.Preserves,Prog.Preserves,Prim.writes] using Ne.symm hc
  | p :: ps, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    exact ⟨preserves_natP (Ne.symm h.1) hc _, preserve_templates c i hc ps h.2⟩

private theorem seq_len {j} (p q : XProg j) (l : Fin j → ℕ) :
    (.seq p q : XProg j).lenBoundT l = q.lenBoundT (p.lenBoundT l) := rfl

private theorem noCount (n : ℕ) :
    (prepTRest (digit_capacity n) (config n) 512).Preserves (mw GCNT) := by
  unfold prepTRest
  refine ⟨?_,preserve_templates _ _ (by decide) _ ?_,?_,?_,
    preserve_templates _ _ (by decide) _ ?_,?_,?_,?_⟩
  · exact Prog.preserves_of_preservesB rfl
  · exact of_decide_eq_true rfl
  · intro j h
    exact False.elim ((show ∀ j, tm31 j ≠ mw GCNT by decide) j h)
  · exact Prog.preserves_of_preservesB rfl
  · exact of_decide_eq_true rfl
  all_goals simp (config := {decide := true}) [XProg.Preserves,Prog.Preserves,Prim.writes,putW,Prog.clr]

theorem count_lower (n : ℕ) (l : Fin 256 → ℕ) :
    1 ≤ (prepTS (digit_capacity n) (config n) (2^50) 512).lenBoundT l (mw GCNT) := by
  unfold prepTS cntS
  iterate 5 rw [seq_len]
  rw [XProg.lenBoundT_of_preserves _ _ (noCount n)]
  rw [XProg.lenBoundT_of_preserves (.prog (Prog.clr (mw 12))) (mw GCNT) (Prog.preserves_of_preservesB rfl)]
  change 1 ≤ embedF (ValVM.mkE capE capE_inj) _ _ ((ValVM.mkE capE capE_inj) 0)
  rw [embedF_apply_self]
  exact positiveCap _ (by decide) _


private noncomputable abbrev templates (n : ℕ) :=
  stepT (degree n) (modulusBits n) (digits n) (columns n) ++
  wordsT (degree n) (modulusBits n) (digits n) (columns n) 512
    (offB (config n)) (offW (digit_capacity n) (config n)) (offPsi (digit_capacity n) (config n))

private abbrev finish : XProg 256 :=
  .seq (.prog (Prog.clr ValVM.tX0)) (.seq (putW (mw OB) [true]) (putW (mw ZB) [false]))

private theorem template_entry (n : ℕ) (l : Fin 256 → ℕ) (i : Fin 256)
    (hi : finish.Preserves i) :
    (tmplS (templates n) (fun _ => []) i).length ≤
      (prepTS (digit_capacity n) (config n) (2^50) 512).lenBoundT l i := by
  have h (k : Fin 256 → ℕ) : (tmplS (templates n) (fun _ => []) i).length ≤
      (tmplP ValVM.tX0 (templates n)).lenBoundT k i := by
    apply XProg.lenBoundT_spec _ _ (fun _ => []) (fun _ => Nat.zero_le _) _ _ i
    rw [law_tmplP _ _ _ rfl (fun p hp he =>
      (show ValVM.tX0 ∉ (templates n).map Prod.fst from of_decide_eq_true rfl)
        (List.mem_map.mpr ⟨p,hp,he⟩))]
    simp
  have after (k : Fin 256 → ℕ) : (tmplS (templates n) (fun _ => []) i).length ≤
      (XProg.seq (tmplP ValVM.tX0 (templates n)) finish).lenBoundT k i := by
    rw [seq_len, XProg.lenBoundT_of_preserves _ _ hi]
    exact h k
  unfold prepTS cntS prepTRest
  iterate 9 rw [seq_len]
  exact after _

private theorem input_lower (n : ℕ) (l : Fin 256 → ℕ) (i : Fin 256) :
    SigabaNeo.Tape.Prog.FirstRound.value n (vmEntry i) ≤
      (prepTS (digit_capacity n) (config n) (2^50) 512).lenBoundT l i := by
  have bound (a b : ℕ) (h : 128^a ≤ b) : n^a ≤ b*(scale n)^a := by
    exact (Nat.pow_le_pow_left (index_le n) a).trans (by rw [mul_pow]; gcongr)
  let N := degree n
  let K := modulusBits n
  let k := digits n
  let d := columns n
  have hN : n^4 ≤ N := by dsimp [N]; rw [degree_eq]; exact bound _ _ (by decide)
  have hK : n^2 ≤ K := by dsimp [K]; rw [modulusBits_eq]; exact bound _ _ (by decide)
  have hd : n^6 ≤ d := by dsimp [d]; rw [columns_eq]; exact bound _ _ (by decide)
  have hk : n^2 ≤ k := hK.trans (by dsimp [K,k,digits]; omega)
  have hVT : n^14 ≤ VT N K k d := calc
    n^14 = n^6*n^2*(n^4*n^2) := by ring
    _ ≤ d*(2*k)*(N*K) := by gcongr <;> omega
    _ ≤ VT N K k d := by unfold VT lenA; omega
  have hK1 := hK.trans (Nat.le_succ K)
  have h20 : n^20 ≤ N*((K+1)*VT N K k d) := calc
    n^20 = n^4*(n^2*n^14) := by ring
    _ ≤ _ := by gcongr
  have h22 : n^22 ≤ 2*(K+1)*(N*((K+1)*VT N K k d)) := calc
    n^22 = n^2*n^20 := by ring
    _ ≤ _ := by apply Nat.mul_le_mul _ h20; omega
  unfold vmEntry
  split
  all_goals try exact Nat.zero_le _
  all_goals rename_i hi
  all_goals rw [show i = Fin.ofNat 256 i.val from Fin.ext (Nat.mod_eq_of_lt i.isLt).symm,hi]
  all_goals first
    | exact (show 1 ≤ _ from count_lower n l)
    | apply le_trans _ (template_entry n l _ (by simp (config := {decide := true}) [XProg.Preserves, Prog.Preserves, Prim.writes, putW, Prog.clr]))
  all_goals first
    | change n^2 ≤ (List.replicate (K+1) false).length; simpa using hK1
    | change n^2 ≤ (List.replicate (2*(K+1)) false).length; simp; omega
    | change n^0 ≤ (List.replicate 2 false).length; simp
    | change n^4 ≤ (List.replicate N false).length; simpa using hN
    | change n^20 ≤ (List.replicate (N*((K+1)*VT N K k d)) false).length; simpa using h20
    | change n^22 ≤ (List.replicate (2*(K+1)*(N*((K+1)*VT N K k d))) false).length; simpa using h22

/-- The initialized register slot holds a bundle-sized unary template. -/
theorem bundle_lower (n : ℕ) (l : Fin 256 → ℕ) :
    n^22 ≤ (prepTS (digit_capacity n) (config n) (2^50) 512).lenBoundT l (mw TSl) := by
  have bound (a b : ℕ) (h : 128^a ≤ b) : n^a ≤ b*(scale n)^a := by
    exact (Nat.pow_le_pow_left (index_le n) a).trans (by rw [mul_pow]; gcongr)
  let N := degree n
  let K := modulusBits n
  let k := digits n
  let d := columns n
  have hN : n^4 ≤ N := by dsimp [N]; rw [degree_eq]; exact bound _ _ (by decide)
  have hK : n^2 ≤ K := by dsimp [K]; rw [modulusBits_eq]; exact bound _ _ (by decide)
  have hd : n^6 ≤ d := by dsimp [d]; rw [columns_eq]; exact bound _ _ (by decide)
  have hk : n^2 ≤ k := hK.trans (by dsimp [K,k,digits]; omega)
  have hVT : n^14 ≤ VT N K k d := calc
    n^14 = n^6*n^2*(n^4*n^2) := by ring
    _ ≤ d*(2*k)*(N*K) := by gcongr <;> omega
    _ ≤ VT N K k d := by unfold VT lenA; omega
  have hK1 := hK.trans (Nat.le_succ K)
  apply le_trans _ (template_entry n l _ (by
    simp (config := {decide := true}) [XProg.Preserves,Prog.Preserves,Prim.writes,putW,Prog.clr]))
  change n^22 ≤ (List.replicate (nBI N K * VT N K k d) false).length
  rw [List.length_replicate]
  calc
    n^22 = (n^2*(n^2*n^4))*n^14 := by ring
    _ ≤ (K+1)*((K+1)*N)*VT N K k d := by gcongr
    _ ≤ _ := by unfold nBI; ring_nf; omega

theorem stream_lower (n : ℕ) (l : Fin 256 → ℕ) : n^50 ≤ (stream n).timeBoundT l := by
  cases n with
  | zero => simp
  | succ n =>
    have hm : Monotone (SigabaNeo.Tape.Prog.FirstRound.value (n+1)) := by
      intro a b h
      cases a with
      | zero => exact Nat.zero_le _
      | succ a =>
        cases b with
        | zero => omega
        | succ b => exact Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_of_succ_le_succ h)
    unfold stream wfB2S wfBodyS
    rw [XProg.timeBoundT_frame]
    apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (Nat.le_add_right ..)
    exact (hm vm_nested_literal).trans
      (XProg.FirstRound.soundWithin 6 (Nat.succ_pos n) runTR vmEntry _ (input_lower _ _)).1

end AdvancedEncryption.RingBTVW.Family.Register
