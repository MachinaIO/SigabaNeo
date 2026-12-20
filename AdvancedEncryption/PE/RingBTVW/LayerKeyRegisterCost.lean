import PE.RingBTVW.LayerRegisterDegree
import PE.RingBTVW.LayerKeyLoaderCost

namespace AdvancedEncryption.RingBTVW.LayerProgram.KeyRegisterCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym SigabaNeo.Tape.ValVM
open Tape.Prog.SpecT Family RegisterDegree

set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
attribute [local irreducible] PolyCost LeadingDegree

private abbrev env (S n : ℕ) := gateEnv (degree (parameterIndex S n)) (modulusBits (parameterIndex S n))
  (digits (parameterIndex S n))
private abbrev V (S n : ℕ) := publicRowBits (degree (parameterIndex S n)) (modulusBits (parameterIndex S n))
private abbrev base (S n : ℕ) : Fin 132 → ℕ := bnd (env S n) σNand
abbrev gateCap (S n : ℕ) := Function.update (base S n) 0 (V S n)

private theorem step_bounds (S n : ℕ) (l : Fin 132 → ℕ) (fits : l ≤ gateCap S n) :
    publicGate.timeBoundT l ≤ pEval (env S n) publicGateCert.cS ∧ publicGate.lenBoundT l ≤ gateCap S n := by
  let m := parameterIndex S n
  have budget := gateBudget (degree m) (modulusBits m) (digits m)
  have hd := budget 1
  change bnd (publicGateCert.θ.map (pEval (gateEnv (degree m) (modulusBits m) (digits m)))) σNand (1 : Fin 132) ≤ top (publicGateCert.θ.map (pEval (gateEnv (degree m) (modulusBits m) (digits m)))) at hd
  rw [gateVariables_eval] at hd
  have width : pEval (env S n) p2kNK = V S n := by
    simp [env,gateEnv,vars,p2kNK,mo,pEval,mEval,V,publicRowBits,digits]; ring
  have lo : gateCap S n ≤ base S n := by
    intro i; by_cases h : i = 0
    · subst i; rw [gateCap,Function.update_self,← width]
      change pEval _ p2kNK ≤ pEval _ pTop
      rw [pEval_of_isTop (p := pTop) rfl]; exact hd
    · rw [gateCap,Function.update_of_ne h]
  have cert := publicGateCert.hS _ budget
  rw [gateVariables_eval] at cert
  have real := cert l (fits.trans lo)
  refine ⟨real.2,fun i => ?_⟩
  by_cases h : i = 0
  · subst i; rw [gateCap,Function.update_self]
    exact (real.1 0).trans_eq (by
      change pEval (env S n) p2kNK = _
      simp [env,gateEnv,vars,p2kNK,mo,pEval,mEval,V,publicRowBits,digits]; ring)
  · rw [gateCap,Function.update_of_ne h]
    exact publicGate_preserves_budget _ _ _ _ (fits.trans lo) i

private def overhead (M V T : ℕ) := (2*M+3)*(7+6*V) + ((2*M+3)*(7+6*V) + (T+(2*M+3)*4))

private theorem cost_le (b : Fin 132 → ℕ) (V T M : ℕ) (B : Fin 120 → ℕ)
    (hb : ∀ i, b i ≤ M) (hv : V ≤ M) (hw : ∀ i, B i ≤ M) (c : Code) :
    costC b V T M B c ≤ physicalTime M V (overhead M V T) B c := by
  induction c with
  | gate =>
    simp only [costC,physicalTime,overhead]
    gcongr <;> exact max_le (by first | apply hb | apply hw | exact max_le (hb _) (hb _))
      (by first | apply hw | exact max_le hv (hw _) | exact max_le (hb _) (hw _))
  | seq p q a b => exact Nat.add_le_add a b
  | ifb i p q a b => exact Nat.add_le_add_right (max_le_max a b) 1
  | rep i p h =>
    dsimp only [costC,physicalTime]; gcongr
  | mvV d s =>
    simp only [costC,physicalTime]; split_ifs
    · nlinarith
    · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (max_le (max_le (hw _) (hw _)) hv)) _)
  | mv d s c =>
    simp only [costC,physicalTime]; split_ifs
    · nlinarith
    · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (max_le (max_le (hw _) (hw _)) (hw _))) _)
  | drop t c =>
    simp only [costC,physicalTime]; split_ifs
    · nlinarith
    · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (max_le (hw _) (hw _))) _)
  | cp d s =>
    simp only [costC,physicalTime,Nat.mul_one]; split_ifs
    · omega
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (max_le (hw _) (hw _))) _
  | clr t | tl t => simpa only [costC,physicalTime,Nat.mul_one] using Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hw t)) 3
  | nop => dsimp [physicalTime,costC]; omega

private theorem env_degrees (S : ℕ) : Degrees (env S) [10,4,2,0,0,0,2] := by
  have sweep : PolyCost (fun n => gateSweep (degree (parameterIndex S n)) (modulusBits (parameterIndex S n))
      (digits (parameterIndex S n))) 10 :=
    ((((PolyCost.const 1).add ((PolyCost.const 2).mul (digits_upper S))).pow 2).mul
      ((PolyCost.const 1).add (ring_upper S))).mul ((PolyCost.const 1).add (width_upper S))
  exact .cons sweep (.cons (ring_upper S) (.cons (width_upper S) (.cons (PolyCost.const 0)
    (.cons (PolyCost.const 0) (.cons (PolyCost.const 0) (.cons (digits_upper S) .nil))))))

private theorem width_poly (S : ℕ) : PolyCost (V S) 8 :=
  ((PolyCost.const 2).mul (digits_upper S)).mul ((ring_upper S).mul (width_upper S))

/-- Execute the actual public-key register interpreter. The supplied capacities
must cover the input and all copies made by its fixed NAND instruction stream. -/
theorem interpreter_bounds (S : ℕ) (l : ℕ → Fin 256 → ℕ) (B : ℕ → Fin 120 → ℕ)
    (valid : ∀ n, validB (V S n) (B n) interpreter = true)
    (fits : ∀ n, l n ≤ encB (gateCap S n) (V S n) (B n))
    (words : ∀ i, LeadingDegree (fun n => B n i) (rank i))
    (peak : PolyCost (fun n => supB (encB (gateCap S n) (V S n) (B n))) 17) :
    LeadingDegree (fun n => (compileA publicGateCert interpreter).toX.timeBoundT (l n)) 41 ∧
    PolyCost (fun n => supB ((compileA publicGateCert interpreter).toX.lenBoundT (l n))) 17 := by
  let cap n := encB (gateCap S n) (V S n) (B n)
  let M n := supB (cap n)
  let T n := pEval (env S n) publicGateCert.cS
  have ht : PolyCost T 26 := ((env_degrees S).polyCost _).weaken (by decide +kernel)
  have arg (n : ℕ) (i : Fin 132) (h : i = 1 ∨ i = 2) : V S n ≤ gateCap S n i := by
    rcases h with rfl | rfl
    all_goals simp [V,gateCap,base,env,σNand,gateEnv,bnd,aGet,p2kNK,mo,vars,pEval,mEval,publicRowBits,digits]
    all_goals apply le_of_eq; ring
  have bounded n := inv_compileA publicGateCert (gateCap S n) (V S n) (T n) (M n) (B n)
    (arg n _ (Or.inl rfl)) (arg n _ (Or.inr rfl)) (fun l h => (step_bounds S n l h).1)
    (fun l h => (step_bounds S n l h).2) le_rfl interpreter
    (show validB (gateCap S n 0) (B n) interpreter = true by simpa only [gateCap,Function.update_self] using valid n)
  have actual n := bounded n (l n) (fits n)
  have scan := ((PolyCost.const 2).mul peak).add (PolyCost.const 3)
  have copy := scan.mul ((PolyCost.const 7).add ((PolyCost.const 6).mul (width_poly S)))
  have gates : LeadingDegree (fun n => overhead (M n) (V S n) (T n)) 26 :=
    (LeadingDegree.of_polyCost (copy.add (copy.add (ht.add (scan.mul (PolyCost.const 4)))))).weaken (by decide)
  have rateBound := time_rateWith (LeadingDegree.of_polyCost peak) (LeadingDegree.of_polyCost (width_poly S)) gates words interpreter
  rw [interpreter_rate_public] at rateBound
  constructor
  · apply rateBound.mono; intro n
    apply (actual n).1.trans
    exact cost_le _ _ _ _ _ (fun i => (encB_tS ..).ge.trans (le_supB (cap n) (tS i)))
      ((encB_tTV ..).ge.trans (le_supB (cap n) tTV))
      (fun i => (encB_tWd ..).ge.trans (le_supB (cap n) (tWd i))) interpreter
  · exact peak.mono fun n => Finset.sup_le fun i _ => ((actual n).2 i).trans (le_supB (cap n) i)

private theorem base_size (S : ℕ) : PolyCost (fun n => supB (gateCap S n)) 17 := by
  have check : ∀ i : Fin 132, pDegree [10,4,2,0,0,0,2] (aGet σNand i.val) ≤ 17 := by decide +kernel
  apply poly_sup _ _ Finset.univ
  intro i
  by_cases h : i = 0
  · subst i; simp only [gateCap,Function.update_self]; exact (width_poly S).weaken (by decide)
  · simp only [gateCap,Function.update_of_ne h]
    exact ((env_degrees S).polyCost _).weaken (check i)

/-- Convert the actual initial word lengths into a copy-stable capacity for each register. -/
theorem clock_of_initial (S : ℕ) (l : ℕ → Fin 256 → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17)
    (initial : ∀ i, LeadingDegree (fun n => l n (tWd i)) (rank i))
    (gate : ∀ n j, l n (tS j) ≤ gateCap S n j)
    (width : ∀ n, l n tTV ≤ V S n)
    (scratch : ∀ n, l n tX0 = 0 ∧ l n tX1 = 0 ∧ l n tX2 = 0) :
    LeadingDegree (fun n => (compileA publicGateCert interpreter).toX.timeBoundT (l n)) 41 ∧
    PolyCost (fun n => supB ((compileA publicGateCert interpreter).toX.lenBoundT (l n))) 17 := by
  let cap n d := max (if 8 ≤ d then V S n else 0)
    (Finset.univ.sup fun j : Fin 120 => if rank j ≤ d then l n (tWd j) else 0)
  let B n j := cap n (rank j)
  have mon (n) : Monotone (cap n) := by
    intro a b h
    apply max_le_max
    · split_ifs <;> omega
    · apply Finset.sup_mono_fun; intro j _; split_ifs <;> omega
  have wfit n i : l n (tWd i) ≤ B n i := by
    apply le_trans _ (le_max_right ..)
    exact (by simp : l n (tWd i) ≤ (if rank i ≤ rank i then l n (tWd i) else 0)).trans
      (Finset.le_sup (f := fun j => if rank j ≤ rank i then l n (tWd j) else 0) (Finset.mem_univ i))
  have deg (d : ℕ) : LeadingDegree (fun n => cap n d) d := by
    have main : LeadingDegree (fun n => if 8 ≤ d then V S n else 0) d := by
      split_ifs with h
      · exact (LeadingDegree.of_polyCost (width_poly S)).weaken h
      · exact (constRate 0).weaken (Nat.zero_le d)
    have words i : LeadingDegree (fun n => if rank i ≤ d then l n (tWd i) else 0) d := by
      split_ifs with h
      · exact (initial i).weaken h
      · exact (constRate 0).weaken (Nat.zero_le d)
    simpa only [cap,max_self] using main.max (leading_sup _ words Finset.univ)
  refine interpreter_bounds S l B ?_ ?_ (fun i => deg (rank i)) ?_
  · intro n; apply valid_of_rank _ copies_fit _ (mon n)
    exact (show V S n ≤ (if 8 ≤ 8 then V S n else 0) by simp).trans (le_max_left ..)
  · intro n j
    rcases tape_cases j with ⟨i,rfl⟩ | rfl | ⟨i,rfl⟩ | rfl | rfl | rfl
    · rw [encB_tS]; exact gate n i
    · rw [encB_tTV]; exact width n
    · rw [encB_tWd]; exact wfit n i
    all_goals rw [encB_hi _ _ _ _ (by decide)]; simp [(scratch n).1,(scratch n).2.1,(scratch n).2.2]
  · apply (((base_size S).max (width_poly S)).max space).mono
    intro n
    apply Finset.sup_le; intro j _
    rcases tape_cases j with ⟨i,rfl⟩ | rfl | ⟨i,rfl⟩ | rfl | rfl | rfl
    · rw [encB_tS]; exact ((le_supB _ _).trans (le_max_left ..)).trans (le_max_left ..)
    · rw [encB_tTV]; exact (le_max_right ..).trans (le_max_left ..)
    · rw [encB_tWd]; apply max_le
      · split_ifs
        · exact (le_max_right ..).trans (le_max_left ..)
        · exact Nat.zero_le _
      · apply Finset.sup_le; intro k _; split_ifs
        · exact (le_supB (l n) (tWd k)).trans (le_max_right ..)
        · exact Nat.zero_le _
    all_goals rw [encB_hi _ _ _ _ (by decide)]; exact Nat.zero_le _

end AdvancedEncryption.RingBTVW.LayerProgram.KeyRegisterCost
