import PE.RingBTVW.LayerKeyInitCost
import PE.RingBTVW.LayerKeyRegisterCost
import PE.RingBTVW.LayerFieldCost

namespace AdvancedEncryption.RingBTVW.LayerProgram.PublicMatrixCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.ValVM SigabaNeo.Tape.Sym
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo Family RegisterDegree KeyInit
open Tape.Prog.SpecT
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] LeadingDegree PolyCost

private abbrev m := parameterIndex
private abbrev N (S n : ℕ) := degree (m S n)
private abbrev K (S n : ℕ) := modulusBits (m S n)
private abbrev V (S n : ℕ) := publicRowBits (N S n) (K S n)
private abbrev slot (S n : ℕ) := bundleBits (N S n) (K S n)
private abbrev one (S n : ℕ) := gadW (N S n) (K S n) (K S n+1)
private abbrev zero (S n : ℕ) := fV (V S n) (nandPKW (N S n) (K S n) (K S n+1)) (one S n) (one S n)
private abbrev wires (S n : ℕ) := wireTemplates S n (N S n) (K S n) (3+n*(S*1020)) (V S n)
  (slot S n) (one S n) (zero S n)
private abbrev fixed (S n : ℕ) := template S n (N S n) (K S n)
private theorem width_poly (S : ℕ) : PolyCost (V S) 8 :=
  ((PolyCost.const 2).mul (digits_upper S)).mul ((ring_upper S).mul (width_upper S))
private theorem slot_poly (S : ℕ) : PolyCost (slot S) 16 := by
  change PolyCost (fun n => bundleBits _ _) _
  simp only [bundleBits_eq]
  exact (((PolyCost.const 8).mul ((digits_upper S).pow 3)).mul ((ring_upper S).pow 2)).mul (width_upper S)
private theorem one_len (S n : ℕ) : (one S n).length = V S n := length_gadW ..
private theorem zero_len (S n : ℕ) : (zero S n).length = V S n := by
  apply (publicGate_step (N S n) (K S n) (K S n+1)).len <;> simp

private theorem wire_le (S n : ℕ) (i : Fin 120) : (fixed S n (tWd i)).length ≤ (wires S n i).length := by
  simp only [fixed,template,enc_tWd,registerWords,Function.update_apply]
  split_ifs <;> first | exact Nat.zero_le _ | exact le_rfl

private theorem wire_rate (S : ℕ) (i : Fin 120) :
    LeadingDegree (fun n => (fixed S n (tWd i)).length) (rank i) :=
  (wire_degree S (N S) (K S) (V S) (slot S) (one S) (zero S)
    (LeadingDegree.of_polyCost (ring_upper S)) (LeadingDegree.of_polyCost (width_upper S))
    (LeadingDegree.of_polyCost (width_poly S)) (LeadingDegree.of_polyCost (slot_poly S))
    (one_len S) (zero_len S) (tree_degree S) i).mono (fun n => wire_le S n i)

private theorem gate_fits (S n : ℕ) (i : Fin 132) :
    (fixed S n (tS i)).length ≤ KeyRegisterCost.gateCap S n i := by
  simp only [fixed,template,enc_tS]
  rcases i with ⟨a,ha⟩
  by_cases h : a < 12
  · interval_cases a <;> simp [gateStore,KeyRegisterCost.gateCap,gateEnv,bnd,σNand,aGet,
      p2kNK,pK,pN,pNK,pk,p2k,p2kN,p4kkNK,pC,mo,vars,pEval,mEval,N,K,m,publicRowBits,digits]
    all_goals apply le_of_eq; ring
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    simp [gateStore,Nat.add_comm 12 v]

private theorem fixed_space (S : ℕ) : PolyCost (fun n => supB (fun i => (fixed S n i).length)) 17 := by
  let lim n := BggLoaderCost.wireLimit (N S n) (K S n) (operandWidth S n) (3+n*(S*1020)) (V S n) (slot S n)
  have hw : PolyCost lim 17 := by
    simp only [lim,BggLoaderCost.wireLimit,operandWidth]
    have idx : PolyCost (fun n : ℕ => n) 1 := PolyCost.index
    have hn := ring_upper S
    have hk := width_upper S
    have hv := width_poly S
    have hs := slot_poly S
    apply PolyCost.weaken
    · with_reducible repeat' first | exact idx | assumption | exact PolyCost.const _ | apply PolyCost.mul | apply PolyCost.add
    · decide
  let g n := (1+2*digits (m S n))^2*(1+N S n)*(1+K S n)
  have hg : PolyCost g 10 := ((((PolyCost.const 1).add ((PolyCost.const 2).mul (digits_upper S))).pow 2).mul
    ((PolyCost.const 1).add (ring_upper S))).mul ((PolyCost.const 1).add (width_upper S))
  apply ((hw.max hg).max (width_poly S)).mono
  intro n
  apply Finset.sup_le; intro i _
  rcases tape_cases i with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩ | rfl | rfl | rfl
  · have budget := gateBudget (N S n) (K S n) (K S n+1) j
    change bnd (publicGateCert.θ.map (pEval (gateEnv (N S n) (K S n) (K S n+1)))) σNand j ≤
      top (publicGateCert.θ.map (pEval (gateEnv (N S n) (K S n) (K S n+1)))) at budget
    rw [gateVariables_eval] at budget
    have fits := gate_fits S n j
    by_cases h : j = 0
    · subst j; simp [fixed,template,enc_tS,gateStore]
    · rw [KeyRegisterCost.gateCap,Function.update_of_ne h] at fits
      exact fits.trans (budget.trans ((le_max_right (lim n) (g n)).trans (le_max_left ..)))
  · simp only [fixed,template,enc_tTV,List.length_replicate]; exact le_max_right ..
  · apply (wire_le S n j).trans
    exact (BggLoaderCost.wire_fits _ _ _ _ _ _ _ _ _ (one_len S n) (zero_len S n).le j).trans
      ((le_max_left (lim n) (g n)).trans (le_max_left ..))
  all_goals simp [fixed,template]

theorem after_frame {a b d} (e : Fin a ↪ Fin b) (p : ℕ → XProg a) (l : ℕ → Fin b → ℕ)
    (entry : PolyCost (fun n => supB (l n)) d)
    (inner : PolyCost (fun n => supB ((p n).lenBoundT (l n ∘ e))) d) :
    PolyCost (fun n => supB ((XProg.frame e (p n)).lenBoundT (l n))) d := by
  apply (by simpa only [max_self] using entry.max inner :
    PolyCost (fun n => max (supB (l n)) (supB ((p n).lenBoundT (l n ∘ e)))) d).mono
  intro n
  apply Finset.sup_le; intro i _
  rcases embedF_cases e (l n) ((p n).lenBoundT (l n ∘ e)) i with ⟨_,h⟩ | ⟨j,_,h⟩
  · exact h.le.trans ((le_supB _ _).trans (le_max_left ..))
  · exact h.le.trans ((le_supB _ _).trans (le_max_right ..))

private noncomputable abbrev eval (S n : ℕ) := evaluateRows S n (N S n) (K S n)
  (digit_capacity (m S n)) (columns (m S n))

private theorem eval_bounds (S : ℕ) (l : ℕ → Fin 256 → ℕ) (input : PolyCost (fun n => supB (l n)) 17) :
    LeadingDegree (fun n => (eval S n).timeBoundT (l n)) 48 ∧
      PolyCost (fun n => supB ((eval S n).lenBoundT (l n))) 17 := by
  let load n := XProg.frame loaderFrame (KeyLoaderCost.loader S n)
  let a n := (load n).lenBoundT (l n)
  let tail := XProg.prog (.prim (.tail (tWd GS)))
  let b n := tail.lenBoundT (a n)
  let init n := install (fixed S n) fixedTapes
  let ready n := (init n).lenBoundT (b n)
  have inner := KeyLoaderCost.bounds S (fun n => l n ∘ loaderFrame) (input.mono fun n =>
    Finset.sup_le fun i _ => le_supB (l n) (loaderFrame i))
  have sa : PolyCost (fun n => supB (a n)) 17 := after_frame loaderFrame _ l input inner.2
  have tailBound n := RingBTVW.Prog.ub_tailX (tWd GS) _ (a n) (le_supB (a n))
  have st : PolyCost (fun n => tail.timeBoundT (a n)) 17 :=
    (((PolyCost.const 2).mul (sa.add (PolyCost.const 1))).add (PolyCost.const 3)).mono fun n => (tailBound n).1
  have sb : PolyCost (fun n => supB (b n)) 17 := sa.mono (fun n => Finset.sup_le fun i _ => (tailBound n).2 i)
  let M n := max (supB (b n)) (supB (fun i => (fixed S n i).length))
  have hm : PolyCost M 17 := sb.max (fixed_space S)
  have installed n := install_bound (fixed S n) (M n)
    (fun i => (le_supB (fun t => (fixed S n t).length) i).trans (le_max_right ..)) fixedTapes (b n)
    (fun i => (le_supB (b n) i).trans (le_max_left ..))
  have ti : PolyCost (fun n => (init n).timeBoundT (b n)) 34 :=
    ((PolyCost.const (fixedTapes.length+1)).mul ((PolyCost.const 20).mul ((hm.add (PolyCost.const 1)).pow 2))).mono
      fun n => (installed n).1
  have sr : PolyCost (fun n => supB (ready n)) 17 := hm.mono fun n => Finset.sup_le fun i _ => (installed n).2 i
  have static (n) (i : Fin 256) (scratch : i ≠ tX2) (data : i ≠ tWd GST) (stream : i ≠ tWd GS) :
      ready n i ≤ (fixed S n i).length := by
    have mem : i ∈ fixedTapes := by simp [fixedTapes,data,stream]
    simpa only [mem,ite_true] using install_word (fixed S n) i scratch fixedTapes (b n)
  have safe (i : Fin 132) : tS i ≠ tX2 ∧ tS i ≠ tWd GST ∧ tS i ≠ tWd GS := by
    have chk : ∀ j : Fin 132, tS j ≠ tX2 ∧ tS j ≠ tWd GST ∧ tS j ≠ tWd GS := by decide +kernel
    exact chk i
  have words i : LeadingDegree (fun n => ready n (tWd i)) (rank i) := by
    by_cases dynamic : i = GST ∨ i = GS
    · rcases dynamic with rfl | rfl <;> exact (LeadingDegree.of_polyCost sr).mono (fun n => le_supB (ready n) _)
    apply (wire_rate S i).mono; intro n
    have sep : ∀ j : Fin 120, tWd j ≠ tX2 := by decide +kernel
    exact static n _ (sep i) (fun e => dynamic (Or.inl (tWd_inj e))) (fun e => dynamic (Or.inr (tWd_inj e)))
  have loop := KeyRegisterCost.clock_of_initial S ready sr words
    (fun n i => (static n _ (safe i).1 (safe i).2.1 (safe i).2.2).trans (gate_fits S n i))
    (fun n => (static n _ (by decide) (by decide) (by decide)).trans (by simp [fixed,template]))
    (fun n => by
      refine ⟨Nat.eq_zero_of_le_zero ((static n tX0 (by decide) (by decide) (by decide)).trans ?_),
        Nat.eq_zero_of_le_zero ((static n tX1 (by decide) (by decide) (by decide)).trans ?_),
        scratch_clear _ (by simp [fixed,template]) _⟩ <;> simp [fixed,template])
  exact ⟨(LeadingDegree.of_polyCost inner.1).add ((LeadingDegree.of_polyCost st).add ((LeadingDegree.of_polyCost ti).add loop.1)),loop.2⟩

noncomputable abbrev matrix (S n : ℕ) := matrixProgram S n (N S n) (K S n) (digit_capacity (m S n)) (columns (m S n))

/-- Complete KeyGen matrix evaluation: load the public rows, execute the NAND
register program, then project the matrix row on the framed arithmetic bank. -/
theorem matrix_bounds (S : ℕ) (l : ℕ → Fin 256 → ℕ) (input : PolyCost (fun n => supB (l n)) 17) :
    LeadingDegree (fun n => (matrix S n).timeBoundT (l n)) 48 ∧
      PolyCost (fun n => supB ((matrix S n).lenBoundT (l n))) 17 := by
  let e := projectionPorts
  let after n := (eval S n).lenBoundT (l n)
  let field n := fieldBlock (N S n) (K S n) (V S n) 0
  have reg := eval_bounds S l input
  have proj := FieldCost.bounds S e (V S) (fun _ => 0) (width_poly S)
    ((PolyCost.const 0).weaken (by decide)) after reg.2
  have t := proj.1.mono (f := fun n => (field n).timeBoundT (after n ∘ e)) fun n => timeBoundT_le_map e _ _
  have sp := proj.2.mono (f := fun n => supB ((field n).lenBoundT (after n ∘ e))) fun n =>
    Finset.sup_le fun j _ => (lenBoundT_map_apply e _ _ j).ge.trans (le_supB _ _)
  exact ⟨reg.1.add (LeadingDegree.of_polyCost t),after_frame e (fun n => .prog (field n)) after reg.2 sp⟩

theorem matrix_size (S : ℕ) : PolyCost (fun n => (matrix S n).size) 17 := by
  let L n := supB (fun i => (fixed S n i).length)
  have space : PolyCost L 17 := fixed_space S
  have init : PolyCost (fun n => (install (fixed S n) fixedTapes).size) 17 :=
    ((PolyCost.const (fixedTapes.length+1)).mul ((PolyCost.const 200).mul (space.add (PolyCost.const 1)))).mono
      fun n => install_size (fixed S n) (L n) (le_supB (fun i => (fixed S n i).length)) fixedTapes
  have proj := FieldCost.program_size S _ (fun _ => 0) (width_poly S) ((PolyCost.const 0).weaken (by decide))
  exact ((KeyLoaderCost.loader_size S).add ((PolyCost.const _).add (init.add (PolyCost.const _)))).add proj

end AdvancedEncryption.RingBTVW.LayerProgram.PublicMatrixCost
