import PE.Impl.RingBTVW.FamilyKeySumDegree
import PE.Impl.RingBTVW.Params.FamilyConf
import PE.Impl.RingBTVW.FamilyRegisterDegree
import PE.Impl.RingBTVW.Prog.WfB2STime
import PE.Impl.RingBTVW.Prog.BlockCost

/-! The 31-tape template constructor used in both stream preparations. -/
namespace AdvancedEncryption.RingBTVW.Family.Register
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Prog.KST
open SigabaNeo.Tape.Sym SigabaNeo.Tape.XProg SigabaNeo.Lattices.Algo
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.WB2

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

private theorem template_sweeps : PolyCost (fun n => simTmplSweeps (degree n) (modulusBits n) (digits n)) 8 := by
  unfold simTmplSweeps
  have hn := ringUpper
  have hK := widthUpper
  have hk := digitsUpper
  apply PolyCost.weaken
  · repeat' first
      | with_reducible assumption
      | with_reducible exact PolyCost.const _
      | with_reducible apply PolyCost.add
      | with_reducible apply PolyCost.mul
  · decide

/-- If the 31 input tapes have degree at most 22, this template costs at most degree 30. -/
theorem template_clock {M : ℕ → ℕ} (hm : PolyCost M 22) :
    PolyCost (fun n => (2*M n+3)*simTmplSweeps (degree n) (modulusBits n) (digits n)) 30 := by
  obtain ⟨A,ha⟩ := hm
  obtain ⟨B,hb⟩ := template_sweeps
  refine ⟨(2*A+3)*B,fun n => ?_⟩
  have hc : 3 ≤ 3*(n+1)^22 := Nat.le_mul_of_pos_right _ (by positivity)
  calc
    _ ≤ (2*(A*(n+1)^22) + 3*(n+1)^22) * (B*(n+1)^8) :=
      Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left _ (ha n)) hc) (hb n)
    _ = _ := by ring

/-- Every written template word has degree at most 14, including the scratch outputs. -/
theorem template_words {M : ℕ → ℕ} (hm : PolyCost M 22) (j : Fin 31) :
    PolyCost (fun n => pEval (tmVars (M n) (degree n) (modulusBits n) (digits n)
      (lenA (degree n) (modulusBits n) (digits n) (columns n))) (aGet σTmF' j.val)) 14 := by
  have hword : PolyCost (fun n => lenA (degree n) (modulusBits n) (digits n) (columns n)) 14 :=
    (columnsUpper.mul ((PolyCost.const 2).mul digitsUpper)).mul (ringUpper.mul widthUpper)
  have hs : Degrees (fun n => tmVars (M n) (degree n) (modulusBits n) (digits n)
      (lenA (degree n) (modulusBits n) (digits n) (columns n))) [22,4,2,2,14] :=
    .cons hm (.cons ringUpper (.cons widthUpper (.cons digitsUpper (.cons hword .nil))))
  have hj : ∀ i : Fin 31, pDegree [22,4,2,2,14] (aGet σTmF' i.val) ≤ 14 := by decide +kernel
  exact (hs.polyCost _).weaken (hj j)

open SigabaNeo.Tape.ValVM

/-- On all tapes except the shared scratch tape, template installation only replaces the
named cells. Repeated destinations take the last value in program order. -/
theorem template_read {k : ℕ} (c i : Fin k) (hi : i ≠ c)
    (ops : List (Fin k × ℕ)) (b : Fin k → ℕ) :
    tmplB c ops b i = ops.foldl (fun old op => if i = op.1 then op.2 else old) (b i) := by
  induction ops generalizing b with
  | nil => rfl
  | cons op rest ih =>
    rw [tmplB,ih,List.foldl_cons]
    simp only [natB,if_neg hi]

theorem embed_cap {a b : ℕ} (e : Fin a ↪ Fin b) {f : Fin b → ℕ} {g : Fin a → ℕ}
    {M : ℕ} (hf : ∀ i, f i ≤ M) (hg : ∀ i, g i ≤ M) : ∀ i, embedF e f g i ≤ M := by
  intro i
  rcases embedF_cases e f g i with ⟨_,h⟩|⟨j,_,h⟩ <;> rw [h]
  · exact hf i
  · exact hg j

private theorem counted_space (W M : ℕ) (b : Fin 256 → ℕ) (hb : ∀ i, b i ≤ M) :
    ∀ j, embedF (mkE cntE cntE_inj) b (cntOutS W b) j ≤ 2*M+3*W := by
  apply embed_cap
  · intro i; have := hb i; omega
  · intro i
    have hG := hb (mw GS)
    have hC := hb (mw GCNT)
    have h1 := hb (mw 1)
    fin_cases i
    · change b (mw GS) ≤ _; omega
    · change b (mw GCNT)+b (mw GS) ≤ _; omega
    · change max (b (mw 1)) (3*W-1) ≤ _; omega
    · exact Nat.zero_le _
    · change b (mw GS) ≤ _; omega

/-- The streaming gate counter uses only linear additional tape space. -/
theorem count_space (W Ic M : ℕ) (b : Fin 256 → ℕ) (hb : ∀ j, b j ≤ M) :
    ∀ j, ccVS W Ic b j ≤ 2*M+3*W+Ic+1 := by
  let vc := embedF (mkE cntE cntE_inj) b (cntOutS W b)
  have hvc : ∀ j, vc j ≤ 2*M+3*W := counted_space W M b hb
  let vc' := Prog.lenBoundT (clr (mw 1)) vc
  have hvc' : ∀ j, vc' j ≤ 2*M+3*W := lenBoundT_le_const (clr (mw 1)) rfl hvc
  change ∀ j, embedF (mkE capE capE_inj) vc' (capOutS Ic vc') j ≤ _
  apply embed_cap
  · intro i; have := hvc' i; omega
  · intro i
    fin_cases i
    · change vc' (mw 1)+Ic ≤ _; have := hvc' (mw 1); omega
    · exact Nat.zero_le _
    · change max (max (vc' (mw 5)) Ic) 1 ≤ _; have := hvc' (mw 5); omega
    · exact Nat.zero_le _
    · change Ic ≤ _; omega

def counterClock (W Ic M : ℕ) :=
  let Q := 2*M+3*W
  Prog.countT (3*W) M (5*M+3*W) + ((2*(Q+1)+3) +
    ((2*Ic+1)*(4*max Q Ic+12) + Prog.capLT Ic (4*Q+max Q Ic+Ic+1)))

theorem counter_clock_le (W Ic M : ℕ) (b : Fin 256 → ℕ) (hb : ∀ i, b i ≤ M) :
    ccTS W Ic b ≤ counterClock W Ic M := by
  let Q := 2*M+3*W
  let v := embedF (mkE cntE cntE_inj) b (cntOutS W b)
  have hv : ∀ i, v i ≤ Q := counted_space W M b hb
  let u := Prog.lenBoundT (clr (mw 1)) v
  have hu : ∀ i, u i ≤ Q := lenBoundT_le_const (clr (mw 1)) rfl hv
  have h5 : supB ![u (mw GCNT),u (mw 1),u (mw 5),u (mw 3),u (mw 4)] ≤ Q := by
    apply SigabaNeo.Tape.XProg.supB_le_of; intro i; fin_cases i <;> first | exact hu (mw GCNT) | exact hu (mw 1) | exact hu (mw 5) | exact hu (mw 3) | exact hu (mw 4)
  have hc : cntTS W b ≤ Prog.countT (3*W) M (5*M+3*W) := by
    unfold cntTS Prog.countT
    have hs : b (mw GS)+b (mw GCNT)+b (mw 1)+b (mw 3)+b (mw 4)+3*W ≤ 5*M+3*W := by
      have := hb (mw GS); have := hb (mw GCNT); have := hb (mw 1); have := hb (mw 3); have := hb (mw 4); omega
    gcongr <;> apply hb
  apply Nat.add_le_add hc (Nat.add_le_add _ _)
  · change 2*(supB v+0)+3 ≤ _
    have := SigabaNeo.Tape.XProg.supB_le_of hv; dsimp only [Q] at *; omega
  · change capTS Ic u ≤ _
    unfold capTS Prog.capLT
    have hq : u (mw GCNT)+u (mw 1)+max (u (mw 5)) Ic+u (mw 4)+Ic+1 ≤ 4*Q+max Q Ic+Ic+1 := by
      have := hu (mw GCNT); have := hu (mw 1); have := hu (mw 4); have := hu (mw 5); omega
    change _ ≤ (2*Ic+1)*(4*max Q Ic+12)+_
    gcongr

theorem counter_clock_degree (W Ic : ℕ) {M : ℕ → ℕ} (hm : PolyCost M 22) :
    PolyCost (fun n => counterClock W Ic (M n)) 44 := by
  unfold counterClock Prog.countT Prog.capLT
  apply PolyCost.weaken
  · repeat' first
      | with_reducible exact hm
      | with_reducible exact PolyCost.const _
      | with_reducible apply PolyCost.add
      | with_reducible apply PolyCost.max
      | with_reducible apply PolyCost.mul
  · decide

/-- The concrete 31-tape input assembled before running the first template constructor. -/
def templateInput (N K k d W Ic x y : ℕ) : Fin 31 → ℕ :=
  let b := fun j => wfIn x y (eW j)
  let counted := ccVS W Ic (Prog.lenBoundT (cp (mw GSC) (mw GS)) b)
  let copied := Prog.lenBoundT (cp (mw GS) (mw GSC)) (Prog.lenBoundT (clr (mw 12)) counted)
  fun j => tmplB tX0 (tmpl31 N K k d) copied (tm31 j)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem template_input_valid (N K k d W Ic x y : ℕ) :
    let l := templateInput N K k d W Ic x y
    l ≤ bnd (tmVars (supB l) N K k (lenA N K k d)) σTmF := by
  dsimp only
  intro j
  fin_cases j <;> first
    | apply (le_supB _ _).trans; simp [bnd,σTmF,σTm,aGet,tmVars,pTop,pEval,mEval]; done
    | exact le_rfl
    | change 0 ≤ _; exact Nat.zero_le _
    | change _ ≤ _; simp (config := {decide := true}) [bnd,σTmF,σTm,aGet,tmVars,q,pEval,mEval,
        templateInput,tmplB,tmpl31,natB] <;> ring_nf <;> exact le_rfl

/-- The predicate preparation clears the low word registers before counting the saved
gate list. Its template constructor receives the same layout as a fresh stream. -/
def predicateTemplateInput (N K k d W Ic : ℕ) (b : Fin 256 → ℕ) : Fin 31 → ℕ :=
  let start := Prog.lenBoundT (clrsP lowW ⨾ cp (mw GS) (mw GSC)) b
  let counted := ccVS W Ic start
  let copied := Prog.lenBoundT (cp (mw GS) (mw GSC)) (Prog.lenBoundT (clr (mw 12)) counted)
  fun j => tmplB tX0 (tmpl31 N K k d) copied (tm31 j)

set_option maxHeartbeats 6000000 in
theorem predicate_template_valid (N K k d W Ic : ℕ) (b : Fin 256 → ℕ) :
    let l := predicateTemplateInput N K k d W Ic b
    l ≤ bnd (tmVars (supB l) N K k (lenA N K k d)) σTmF := by
  dsimp only
  intro j
  fin_cases j <;> first
    | apply (le_supB _ _).trans; simp [bnd,σTmF,σTm,aGet,tmVars,pTop,pEval,mEval]; done
    | exact le_rfl
    | change 0 ≤ _; exact Nat.zero_le _
    | change _ ≤ _; simp (config := {decide := true}) [bnd,σTmF,σTm,aGet,tmVars,q,pEval,mEval,
        predicateTemplateInput,tmplB,tmpl31,natB] <;> ring_nf <;> exact le_rfl

/-- The constructor's real framed program has the stated clock on a prepared layout. -/
theorem template_phase {M : ℕ → ℕ} (hm : PolyCost M 22) (b : ℕ → Fin 256 → ℕ)
    (hin : ∀ n, (fun j => b n (tm31 j)) ≤ bnd (tmVars (M n) (degree n) (modulusBits n)
      (digits n) (lenA (degree n) (modulusBits n) (digits n) (columns n))) σTmF)
    (hcap : ∀ n j, b n (tm31 j) ≤ M n) :
    PolyCost (fun n => (.frame (mkE tm31 tm31_inj) (.prog simTmplP) : XProg 256).timeBoundT (b n)) 30 := by
  apply (template_clock hm).mono
  intro n
  exact ((ph_tm (config n) (M n) (b n) (hin n) (hcap n)) (b n) le_rfl).1

end AdvancedEncryption.RingBTVW.Family.Register
