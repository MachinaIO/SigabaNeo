import PE.Impl.RingBTVW.FamilyRegisterDegree
import SigabaNeoStd.Lattices.ProgAlgo.ValCost

/-! Polynomial degrees of the per-register VM clock. A repetition uses the degree
of its own counter. The degree of a gate includes the certified inner step. -/
namespace AdvancedEncryption.RingBTVW.Family.Register
open SigabaNeo SigabaNeo.Tape.ValVM

def clockDegree (bs : Fin 132 → ℕ) (V step ambient : ℕ) (B : Fin 120 → ℕ) : Code → ℕ
  | .gate d a b => max (max (bs 1) (max V (B a)) + V)
      (max (max (bs 2) (max V (B b)) + V)
        (max step (max (max (bs 0) (bs 1)) (max (bs 2) (B d)))))
  | .mvV d s => if d = s then 0 else max (max (B s) (B d)) V + V
  | .mv d s c => if d = s ∨ d = c ∨ s = c then 0 else max (max (B s) (B d)) (B c) + B c
  | .cp d s => if d = s then 0 else max (B d) (B s)
  | .drop t c => if t = c then 0 else max (B t) (B c) + B c
  | .clr t | .tl t => B t
  | .rep c p => B c + max ambient (clockDegree bs V step ambient B p)
  | .seq p q | .ifb _ p q => max (clockDegree bs V step ambient B p) (clockDegree bs V step ambient B q)
  | .nop => 0

private theorem bounded_constant (v : ℕ) : PolyCost (fun _ => v) 0 := PolyCost.const v

attribute [local irreducible] PolyCost in
theorem clockDegree_sound {bs : ℕ → Fin 132 → ℕ} {B : ℕ → Fin 120 → ℕ}
    {V step ambient : ℕ → ℕ} {ds : Fin 132 → ℕ} {dw : Fin 120 → ℕ} {v t m}
    (hs : ∀ i, PolyCost (fun n => bs n i) (ds i)) (hw : ∀ i, PolyCost (fun n => B n i) (dw i))
    (hv : PolyCost V v) (ht : PolyCost step t) (hm : PolyCost ambient m) (c : Code) :
    PolyCost (fun n => costC (bs n) (V n) (step n) (ambient n) (B n) c)
      (clockDegree ds v t m dw c) := by
  induction c <;> simp only [costC, clockDegree]
  all_goals try split_ifs
  all_goals
    apply PolyCost.weaken
    · repeat' first
        | with_reducible assumption
        | with_reducible exact hs _
        | with_reducible exact hw _
        | with_reducible exact bounded_constant _
        | with_reducible apply PolyCost.add
        | with_reducible apply PolyCost.mul
        | with_reducible apply PolyCost.max
    · first | exact le_rfl | simpa only [Nat.zero_add, Nat.add_zero, Nat.max_zero, Nat.zero_max] using (le_refl _)

open SigabaNeo.Tape SigabaNeo.Tape.XProg

/-- Apply the degree to the clock of the compiled machine on its actual input lengths. -/
theorem compiled_clock {H : List ℕ → Prop} {P : Tape.Prog 132} (cert : StepCert H P)
    {bs : ℕ → Fin 132 → ℕ} {B : ℕ → Fin 120 → ℕ}
    {V step ambient : ℕ → ℕ} {ds : Fin 132 → ℕ} {dw : Fin 120 → ℕ} {v t m}
    (hs : ∀ i, PolyCost (fun n => bs n i) (ds i)) (hw : ∀ i, PolyCost (fun n => B n i) (dw i))
    (hv : PolyCost V v) (ht : PolyCost step t) (hm : PolyCost ambient m)
    (h1 : ∀ n, V n ≤ bs n 1) (h2 : ∀ n, V n ≤ bs n 2)
    (hp : ∀ n l, l ≤ bs n → P.timeBoundT l ≤ step n)
    (ho : ∀ n l, l ≤ bs n → P.lenBoundT l ≤ bs n)
    (hM : ∀ n, supB (encB (bs n) (V n) (B n)) ≤ ambient n)
    (c : Code) (hvalid : ∀ n, validB (bs n 0) (B n) c = true)
    (l : ℕ → Fin 256 → ℕ) (hl : ∀ n, l n ≤ encB (bs n) (V n) (B n)) :
    PolyCost (fun n => (compileA cert c).toX.timeBoundT (l n)) (clockDegree ds v t m dw c) :=
  (clockDegree_sound hs hw hv ht hm c).mono fun n =>
    (inv_compileA cert (bs n) (V n) (step n) (ambient n) (B n)
      (h1 n) (h2 n) (hp n) (ho n) (hM n) c (hvalid n) (l n) (hl n)).1

open AdvancedEncryption.RingBTVW.Prog.WB2

/-- Coarse specializations charge the internal step at degree 36, even when every
word register is given the stream-wide bound of degree 22. -/
theorem top_code_degree : clockDegree (fun _ => 14) 14 36 22 (fun _ => 22) fhatFullCR ≤ 220 := by
  set_option maxRecDepth 100000 in decide +kernel

theorem predicate_code_degree :
    clockDegree (fun _ => 14) 14 36 22 (fun _ => 22) gswFullCR ≤ 88 := by
  set_option maxRecDepth 100000 in decide +kernel

theorem valid_constant (b word : ℕ) (h : b ≤ word) (c : Code) :
    validB b (fun _ => word) c = true := by
  induction c <;> simp_all [validB]


open AdvancedEncryption.RingBTVW.Prog SigabaNeo.Tape.Prog SigabaNeo.Tape.Prog.StepT SigabaNeo.Tape.Sym
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- A fixed finite set of tape lengths has a common polynomial coefficient. -/
private theorem sup_degree {k d : ℕ} {l : ℕ → Fin k → ℕ}
    (h : ∀ i, PolyCost (fun n => l n i) d) : PolyCost (fun n => supB (l n)) d := by
  choose C hC using h
  refine ⟨supB C,fun n => Finset.sup_le fun i _ => ?_⟩
  exact (hC i n).trans (Nat.mul_le_mul_right _ (le_supB C i))


theorem top_operands (N K k d : ℕ) :
    bsT N K k d 1 = VT N K k d ∧ bsT N K k d 2 = VT N K k d := by
  change pEval [0,N,K,k,d] pV = _ ∧ pEval [0,N,K,k,d] pV = _
  constructor <;> simp [pV,pEval,mEval,VT,lenA] <;> ring

/-- Degree of the compiled top evaluation on the specified logical word bounds. -/
theorem top_run_degree {B : ℕ → Fin 120 → ℕ} {dw : Fin 120 → ℕ}
    (hw : ∀ i, PolyCost (fun n => B n i) (dw i)) (hm : ∀ i, dw i ≤ 22)
    (ok : ∀ n, validB (bsT (degree n) (modulusBits n) (digits n) (columns n) 0) (B n) fhatFullCR = true)
    (l : ℕ → Fin 256 → ℕ) (hl : ∀ n, l n ≤ encB
      (bsT (degree n) (modulusBits n) (digits n) (columns n))
      (VT (degree n) (modulusBits n) (digits n) (columns n)) (B n)) :
    PolyCost (fun n => runTR.timeBoundT (l n)) (clockDegree (fun _ => 14) 14 36 22 dw fhatFullCR) := by
  let bs n := bsT (degree n) (modulusBits n) (digits n) (columns n)
  let V n := VT (degree n) (modulusBits n) (digits n) (columns n)
  have hs (i : Fin 132) : PolyCost (fun n => bs n i) 14 := (stepTape_degree i).1
  have h1 (n) : bs n 1 = V n := (top_operands ..).1
  have h2 (n) : bs n 2 = V n := (top_operands ..).2
  have hv : PolyCost V 14 := by simpa only [h1] using hs 1
  have ha : PolyCost (fun n => supB (encB (bs n) (V n) (B n))) 22 := by
    apply sup_degree
    intro t
    simp only [encB]
    split
    · exact (hs _).weaken (by decide)
    split
    · exact hv.weaken (by decide)
    split
    · exact (hw _).weaken (hm _)
    exact (PolyCost.const 0).weaken (by decide)
  exact compiled_clock (nocert (simStepP ginvTopP)) hs hw hv stepTop_degree ha
    (fun n => (h1 n).ge) (fun n => (h2 n).ge) (fun n _ h => stepTop_bound n h)
    (fun n l h => ((xsound_simStepP [0,degree n,modulusBits n,digits n,columns n] trivial l h).1).trans
      fun t => aLe_spec _ aLe_out_top t.val)
    (fun _ => le_rfl) _ ok l hl

theorem predicate_operands (N K k d : ℕ) :
    bsG N K k d 1 = VG N K k d ∧ bsG N K k d 2 = VG N K k d := by
  change pEval [0,N,K,k,d] pVG = _ ∧ pEval [0,N,K,k,d] pVG = _
  constructor <;> simp [pVG,pEval,mEval,VG,lenA] <;> ring

/-- Degree of the compiled predicate evaluation on the specified logical word bounds. -/
theorem predicate_run_degree {B : ℕ → Fin 120 → ℕ} {dw : Fin 120 → ℕ}
    (hw : ∀ i, PolyCost (fun n => B n i) (dw i)) (hm : ∀ i, dw i ≤ 22)
    (ok : ∀ n, validB (bsG (degree n) (modulusBits n) (digits n) (columns n) 0) (B n) gswFullCR = true)
    (l : ℕ → Fin 256 → ℕ) (hl : ∀ n, l n ≤ encB
      (bsG (degree n) (modulusBits n) (digits n) (columns n))
      (VG (degree n) (modulusBits n) (digits n) (columns n)) (B n)) :
    PolyCost (fun n => runGR.timeBoundT (l n)) (clockDegree (fun _ => 14) 14 36 22 dw gswFullCR) := by
  let bs n := bsG (degree n) (modulusBits n) (digits n) (columns n)
  let V n := VG (degree n) (modulusBits n) (digits n) (columns n)
  have hs (i : Fin 132) : PolyCost (fun n => bs n i) 14 := (stepTape_degree i).2
  have h1 (n) : bs n 1 = V n := (predicate_operands ..).1
  have h2 (n) : bs n 2 = V n := (predicate_operands ..).2
  have hv : PolyCost V 14 := by simpa only [h1] using hs 1
  have ha : PolyCost (fun n => supB (encB (bs n) (V n) (B n))) 22 := by
    apply sup_degree
    intro t
    simp only [encB]
    split
    · exact (hs _).weaken (by decide)
    split
    · exact hv.weaken (by decide)
    split
    · exact (hw _).weaken (hm _)
    exact (PolyCost.const 0).weaken (by decide)
  exact compiled_clock (nocert (simStepP ginvGswP)) hs hw hv stepGsw_degree ha
    (fun n => (h1 n).ge) (fun n => (h2 n).ge) (fun n _ h => stepGsw_bound n h)
    (fun n l h => ((xsound_simStepG [0,degree n,modulusBits n,digits n,columns n] trivial l h).1).trans
      fun t => aLe_spec _ aLe_out_gsw t.val)
    (fun _ => le_rfl) _ ok l hl

end AdvancedEncryption.RingBTVW.Family.Register
