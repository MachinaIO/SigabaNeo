import PE.Impl.RingBTVW.FamilyRegisterFlow
import PE.Impl.RingBTVW.FamilyTemplateDegree

/-! Length and time of the two initializations on the streaming evaluator's own tapes. -/
namespace AdvancedEncryption.RingBTVW.Family.Register
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym SigabaNeo.Tape.ValVM
open SigabaNeo.Encode SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Tape.XProg SigabaNeo.Tape.Prog.KST
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.WB2

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def firstCopy : Bool → Prog 256
  | false => cp (mw GSC) (mw GS)
  | true => clrsP lowW ⨾ cp (mw GS) (mw GSC)

private def counted (pred : Bool) (b : Fin 256 → ℕ) :=
  ccVS 512 (2^50) ((firstCopy pred).lenBoundT b)

private def assigned (pred : Bool) (n : ℕ) (b : Fin 256 → ℕ) :=
  tmplB tX0 (tmpl31 (degree n) (modulusBits n) (digits n) (columns n))
    ((cp (mw GS) (mw GSC)).lenBoundT ((clr (mw 12)).lenBoundT (counted pred b)))

def prepCap (pred : Bool) (n : ℕ) (b : Fin 256 → ℕ) :=
  SigabaNeo.Tape.supB (fun j => assigned pred n b (tm31 j))

private theorem first_bound (pred : Bool) {b : Fin 256 → ℕ} {M : ℕ} (h : ∀ i, b i ≤ M) :
    ∀ i, (firstCopy pred).lenBoundT b i ≤ M := by
  apply lenBoundT_le_const _ _ h
  cases pred <;> rfl

private theorem literal31 (n : ℕ) :
    ∀ x ∈ tmpl31 (degree n) (modulusBits n) (digits n) (columns n), x.2 ≤ registerBudget n :=
  register_budget_covers (List.mem_cons_self ..)

private theorem literalTG (n : ℕ) :
    (∀ x ∈ WB2.stepT (degree n) (modulusBits n) (digits n) (columns n) ++
      wordsT (degree n) (modulusBits n) (digits n) (columns n) 512 (offB (config n))
        (offW (digit_capacity n) (config n)) (offPsi (digit_capacity n) (config n)), x.2 ≤ registerBudget n) ∧
    (∀ x ∈ stepG (degree n) (modulusBits n) (digits n) (columns n) ++
      wordsG (degree n) (modulusBits n) (digits n) (columns n) 512 (offPsi (digit_capacity n) (config n))
        (offR (digit_capacity n) (config n)) (offPsi (digit_capacity n) (config n)+
          nA*lenPsi (degree n) (modulusBits n) (digits n)), x.2 ≤ registerBudget n) := by
  constructor <;> intro x hx <;> rcases List.mem_append.mp hx with h|h
  all_goals exact register_budget_covers (by simp only [registerTemplates,List.mem_cons,List.not_mem_nil,or_false]; tauto) x h

private noncomputable def countBudget (n m : ℕ) := 2*m+3*512+2^50+1+registerBudget n

attribute [local irreducible] PolyCost in
private theorem countBudget_degree {m : ℕ → ℕ} (hm : PolyCost m 22) :
    PolyCost (fun n => countBudget n (m n)) 22 := by
  unfold countBudget
  exact (((((PolyCost.const 2).mul hm).add (PolyCost.const (3*512))).add (PolyCost.const (2^50))).add
    (PolyCost.const 1)).add register_budget_degree

private theorem assigned_bound (pred : Bool) (n M : ℕ) (b : Fin 256 → ℕ) (hb : ∀ i, b i ≤ M) :
    ∀ i, assigned pred n b i ≤ countBudget n M := by
  have hc := count_space 512 (2^50) M _ (first_bound pred hb)
  apply tmplB_le
  · apply lenBoundT_le_const (cp (mw GS) (mw GSC)) rfl
    apply lenBoundT_le_const (clr (mw 12)) rfl
    intro i
    exact (hc i).trans (Nat.le_add_right ..)
  · intro x hx; exact (literal31 n x hx).trans (Nat.le_add_left ..)

theorem prepCap_degree {m : ℕ → ℕ} (pred : Bool) (b : ℕ → Fin 256 → ℕ)
    (hm : PolyCost m 22) (hb : ∀ n i, b n i ≤ m n) :
    PolyCost (fun n => prepCap pred n (b n)) 22 := by
  apply (countBudget_degree hm).mono
  intro n
  exact SigabaNeo.Tape.Prog.supB_le_of (fun j => assigned_bound pred n (m n) (b n) (hb n) (tm31 j))

noncomputable def prepTime (p : Bool) (n : ℕ) (b : Fin 256 → ℕ) :=
  match p with
  | false => tTS (digit_capacity n) (config n) 512 (2^50) b (prepCap p n b)
  | true => tGS (digit_capacity n) (config n) 512 (2^50) b (prepCap p n b)

attribute [local irreducible] PolyCost in
theorem prep_time_degree {m : ℕ → ℕ} (pred : Bool) (b : ℕ → Fin 256 → ℕ)
    (hm : PolyCost m 22) (hb : ∀ n i, b n i ≤ m n) :
    PolyCost (fun n => prepTime pred n (b n)) 44 := by
  let z n := prepCap pred n (b n)
  have hz : PolyCost z 22 := prepCap_degree pred b hm hb
  obtain ⟨C,hC⟩ := uniform_wordCap (b := fun n (i : Fin 31) =>
    pEval (tmVars (z n) (degree n) (modulusBits n) (digits n)
      (lenA (degree n) (modulusBits n) (digits n) (columns n))) (aGet σTmF' i.val))
    (d := fun _ => 14) (template_words hz)
  let M n := countBudget n (m n)+wordCap C n 14
  have hM : PolyCost M 22 := (countBudget_degree hm).add
    (show PolyCost (fun n => wordCap C n 14) 14 from by unfold PolyCost; exact ⟨C,fun _ => le_rfl⟩)
  have hinit n i : b n i ≤ M n := by
    have h := hb n i; unfold M countBudget; omega
  have hcount n i : counted pred (b n) i ≤ M n := by
    have h := count_space 512 (2^50) (m n) _ (first_bound pred (hb n)) i
    unfold counted M countBudget; omega
  have hout n : ∀ i, tmOut (config n) (z n) (assigned pred n (b n)) i ≤ M n := by
    apply embed_cap
    · intro i; exact (assigned_bound pred n (m n) (b n) (hb n) i).trans (Nat.le_add_right ..)
    · intro i; exact (hC n i).trans (Nat.le_add_left ..)
  have hlit n : registerBudget n ≤ M n := by unfold M countBudget; omega
  have hc := counter_clock_degree 512 (2^50) hm
  have ht := template_clock hz
  have hu : PolyCost (fun n => 120*uT (M n+40)) 44 := by
    unfold uT
    apply PolyCost.weaken
    · repeat' first | with_reducible exact hM | with_reducible exact PolyCost.const _
                    | with_reducible apply PolyCost.add | with_reducible apply PolyCost.mul
    · decide
  apply ((hc.add ht).add hu).mono
  intro n
  have count := counter_clock_le 512 (2^50) (m n) _ (first_bound pred (hb n))
  have h31 := fun x hx => (literal31 n x hx).trans (hlit n)
  cases pred
  · have bound := tTS_le (digit_capacity n) (config n) 512 (2^50) (b n) (z n) (M n)
      (hinit n) (hcount n) (hout n) h31 (fun x hx => ((literalTG n).1 x hx).trans (hlit n))
    apply bound.trans
    apply Nat.add_le_add (Nat.add_le_add_right count _)
    apply Nat.mul_le_mul (by decide : 90 ≤ 120)
    have h : M n + 6 ≤ M n + 40 := by omega
    unfold uT
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
  · exact (tGS_le (digit_capacity n) (config n) 512 (2^50) (b n) (z n) (M n)
      (hinit n) (hcount n) (hout n) h31 (fun x hx => ((literalTG n).2 x hx).trans (hlit n))).trans
      (Nat.add_le_add_right (Nat.add_le_add_right count _) _)

end AdvancedEncryption.RingBTVW.Family.Register
