import PE.Impl.ExpLUT.Asymptotic.RedMidPacketBudget
import PE.Impl.ExpLUT.Asymptotic.RedMidPacketReference
import PE.Impl.ExpLUT.Asymptotic.ScaledCertificate
import PE.Impl.ExpLUT.Asymptotic.Reduction

/-! Compiled runtime and transition-table bounds for the complete public packet builder. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.MidCost.Packet
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.RedKeyMid AdvancedEncryption.ExpLUT.Prog.RedKeyPkt
open AdvancedEncryption.ExpLUT.Prog.RedKeyC3M AdvancedEncryption.ExpLUT.Prog.RedKeyC4
open AdvancedEncryption.ExpLUT.Prog.KeyTime ResourceScale

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private theorem templateList {base : ℕ} (hb : 0 < base) :
    ∀ (ops : List (Fin 64 × TemplateWord)) (refs : List (Fin 64 × ℕ)),
      (∀ op ∈ ops, op.2.value.length ≤ base) →
      List.Forall₂ (fun op ref => op.1 = ref.1 ∧ (64 < ref.2 ∨ op.2.value.length ≤ ref.2)) ops refs →
      ADRealizes base (twL refs) (templateOpsC ops)
  | [], [], _, _ => .a (.c _)
  | (r,w)::ops, (s,v)::refs, h, h' => by
    obtain ⟨⟨eq,bound⟩,tail⟩ := List.forall₂_cons.mp h'
    change r = s at eq; subst s
    exact .s (.tw _ _ _ (bound.elim
      (fun hv => (h _ List.mem_cons_self).trans (base_le _ _ hb hv)) (fun hw => hw.trans (extens hb _))))
      (templateList hb ops refs (fun _ hm => h _ (List.mem_cons_of_mem _ hm)) tail)

private theorem templates {base : ℕ} (hb : 0 < base) {ops refs}
    (h : lengths ops ≤ base)
    (h' : List.Forall₂ (fun op ref => op.1 = ref.1 ∧ (64 < ref.2 ∨ op.2.value.length ≤ ref.2)) ops refs) :
    ADRealizes base (twL refs) (templateOpsC ops) :=
  templateList hb ops refs (fun _ hm => (each hm).trans h) h'

-- Each row either has a large reference slot, or a fixed width checked from its literal.
local macro "matchRows" : tactic => `(tactic| (
  repeat' refine List.Forall₂.cons ⟨rfl, by
    first | apply Or.inl; decide
          | apply Or.inr; simp only [TemplateWord.value,List.length_replicate,List.length_cons,
              List.length_nil] <;> first | rfl | omega | decide⟩ ?_
  exact .nil))

private theorem constReal (D : Dims) (db : D.b = 22) {b} (hb : 0 < b) (h : lengths (pkConstOps D) ≤ b) :
    ADRealizes b constants (pkConstC D) := by
  refine .s (.a (.c _)) (.s (.a (.c _)) (templates hb h ?_))
  matchRows

private theorem cfReal (D : Dims) {b} (hb : 0 < b) (h : budget D ≤ b) :
    ADRealizes b m3Cf (pkCfC D) := by
  obtain ⟨_,_,_,_,hs,hm,hd,_⟩ := bounds D
  unfold m3Cf pkCfC
  refine .a (.s (.c _) (.s (.nat _ _ _ _ ?_) (.s (.c _) (.s (.c _) (.s (.c _) (.s (.nat _ _ _ _ ?_)
    (.s (.c _) (.s (.c _) (.s (.nat _ _ _ _ ?_) (.c _))))))))))
  · exact (hd.trans h).trans (base_le _ _ hb (by decide))
  · exact (hs.trans h).trans (base_le _ _ hb (by decide))
  · exact (hm.trans h).trans (base_le _ _ hb (by decide))

private theorem swReal (D : Dims) {b} (hb : 0 < b) (h : lengths (pkSwOps D) ≤ b) :
    ADRealizes b (twL m3SwL) (templateOpsC (pkSwOps D)) := by
  apply templates hb h
  matchRows

private theorem pbReal (D : Dims) (db : D.b = 22) {b} (hb : 0 < b) (h : lengths (pkPbOps D) ≤ b) :
    ADRealizes b publicTemplates (templateOpsC (pkPbOps D)) := by
  apply templates hb h
  matchRows

private theorem lpReal (D : Dims) (db : D.b = 22) {b} (hb : 0 < b) (h : lengths (pkLpOps D) ≤ b) :
    ADRealizes b (twL m3LpL) (templateOpsC (pkLpOps D)) := by
  apply templates hb h
  matchRows

private theorem realization (n b : ℕ) (h : budget (dims n) ≤ b) :
    ADRealizes b reference (@pkOf (reductionConfig n) (pktC (dims n))) := by
  obtain ⟨hc,hs,hp,hl,_,_,_,_,_,hpos⟩ := bounds (dims n)
  have hb := hpos.trans_le h
  exact .s (constReal _ rfl hb (hc.trans h)) (.s (cfReal _ hb h) (.s (.a (.c _))
    (.s (swReal _ hb (hs.trans h)) (.s (.a (.c _)) (.s (pbReal _ rfl hb (hp.trans h))
    (.s (.a (.c _)) (.s (lpReal _ rfl hb (hl.trans h)) (.a (.c _)))))))))

private def acWeight (b : ℕ) : AC → ℕ
  | .c c => codeWeight c
  | .nat _ _ v => 3*lift b v+1
  | .s p q => acWeight b p + acWeight b q

private def adWeight (b : ℕ) : AD → ℕ
  | .a a => acWeight b a
  | .tw _ v => 3*lift b v+2
  | .s p q => adWeight b p + adWeight b q

private theorem weightA {b a c} (h : ACRealizes b a c) : codeWeight c ≤ acWeight b a := by
  induction h with
  | c => exact le_rfl
  | nat r u v w hw => exact (weight_natC _ _ _).trans (by unfold acWeight; omega)
  | s _ _ ih jh => exact Nat.add_le_add ih jh

private theorem weightD {b a c} (h : ADRealizes b a c) : codeWeight c ≤ adWeight b a := by
  induction h with
  | a h => exact weightA h
  | tw r v w hw =>
    apply (weight_templateWord _ _).trans
    cases w <;> simp only [TemplateWord.weightBound,TemplateWord.value,List.length_replicate,adWeight] at * <;> omega
  | s _ _ ih jh => exact Nat.add_le_add ih jh

private theorem weightPolyA (a : AC) {b} (h : PolynomiallyBounded b) : PolynomiallyBounded (fun n => acWeight (b n) a) := by
  induction a with
  | c => exact .const _
  | nat _ _ v => exact ((PolynomiallyBounded.const 3).mul (polynomial h v)).add (.const 1)
  | s _ _ ih jh => exact ih.add jh

private theorem weightPolyD (a : AD) {b} (h : PolynomiallyBounded b) : PolynomiallyBounded (fun n => adWeight (b n) a) := by
  induction a with
  | a a => exact weightPolyA a h
  | tw _ v => exact ((PolynomiallyBounded.const 3).mul (polynomial h v)).add (.const 2)
  | s _ _ ih jh => exact ih.add jh

theorem polynomial_weight : PolynomiallyBounded (fun n => codeWeight (@pkOf (reductionConfig n) (pktC (dims n)))) :=
  (weightPolyD reference polynomial_budget).mono_of_le fun n => weightD (realization n _ le_rfl)

def clock := adClock reference

theorem polynomial_clock {m} (h : PolynomiallyBounded m) : PolynomiallyBounded (fun n => clock (m n)) :=
  polynomial_adClock reference h

theorem packetCert (n b : ℕ) (h : budget (dims n) ≤ b) (x : Fin 64 → ℕ) (hx : x ≤ bx (box b m3In)) :
    Cert (compile (@pkOf (reductionConfig n) (pktC (dims n))))
      (layout (lift b (2^150)) (dims n).N (dims n).K x)
      (layout (lift b (2^150)) (dims n).N (dims n).K (bx (box b (c4In.set 31 256)))) (clock (lift b (2^150))) := by
  obtain ⟨hc,hs,hp,hl,_,_,_,hk,hn,hpos⟩ := bounds (dims n)
  have hb := hpos.trans_le h
  have d : Dimensions b (2^150) (2^24) (2^16) (dims n).N (dims n).K :=
    ⟨hb,by decide,by decide,by decide,by decide,(hn.trans h).trans (base_le _ _ hb (by decide)),
      (hk.trans h).trans (base_le _ _ hb (by decide))⟩
  exact ResourceScale.m3_cert d (realization n b h) checked (by
    simp [onlyBoxes,allHints,m3H0,m3H1,m3H2,m3H3,m3H4,m3H5,m3H6,m3H7,hints8]) x hx

end AdvancedEncryption.ExpLUT.Asymptotic.MidCost.Packet
