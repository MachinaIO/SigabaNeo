import PE.Impl.ExpLUT.Asymptotic.RedAccounting
import PE.Impl.ExpLUT.Asymptotic.RedTailCost
import PE.Impl.ExpLUT.Prog.RedKeyTGuard

/-! Guard and invalid-branch costs for the scratch-clearing reduction key handler. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.KeyReduction
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.Prog
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime AdvancedEncryption.ExpLUT.Prog.RedKeyM
open AdvancedEncryption.ExpLUT.Prog.RedKeyT AdvancedEncryption.PE.Generic
open scoped SigabaNeo.Tape.Prog

set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

private theorem append_poly : PolyRun (fun _ => .prog (appT (0 : Fin 247) 1 2 3)) := by
  intro m hm
  refine ⟨fun n => (4*m n+6)*(2*(2*m n)+5), fun n => 2*m n,by key_poly,by key_poly,?_⟩
  intro n l hl
  change ∀ i, l i ≤ m n at hl
  have h := appT_bounds (o := (0 : Fin 247)) (x := 1) (a := 2) (b := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) l (S := 2*m n) (fun i => (hl i).trans (by omega))
    (by have := hl 0; have := hl 1; omega)
  dsimp only
  refine ⟨h.1.trans (by gcongr; exact hl 1),fun i => (h.2 i).trans ?_⟩
  change _ ≤ 2*m n
  split_ifs <;> have := hl i <;> have := hl 0 <;> have := hl 1 <;> omega

theorem invalidTail_poly : PolyRun (fun n =>
    .seq (.seq (natP (1 : Fin 247) 2 (codecSize (keyEnc (dims n)))) (.prog (appT 0 1 2 3 ⨾ clr 1))) (.prog (clr 2))) := by
  have post := append_poly.seq (PolyRun.primitive (.clear 1))
  have post' : PolyRun (fun _ => .prog (appT (0 : Fin 247) 1 2 3 ⨾ clr 1)) := by
    intro m hm; obtain ⟨t,s,ht,hs,h⟩ := post m hm
    exact ⟨t,s,ht,hs,fun n l hl => h n l hl⟩
  exact ((PolyRun.literal (1 : Fin 247) 2 (by decide) Candidate.polynomial_encoding).seq post').seq
    (PolyRun.primitive (.clear 2))

theorem clear2 (S : ℕ) (hPS : predLen ≤ S) :
    Cert (.prog (clr (2 : Fin 247))) (gF S predLen) (io2 S predLen 0) (2*(S+1)+3) := by
  have h := XProg.VB.prim (.clear (2 : Fin 247)) (fun t => (gF_le_gE S predLen t).trans (gE_le hPS t))
  apply (Cert.ofVB h).mono le_rfl _ le_rfl
  intro t
  simp only [Prim.lenT,Function.update_apply,gF,io2]
  split_ifs at * <;> simp_all <;> omega

theorem clear12 (S : ℕ) (hPS : predLen ≤ S) :
    Cert (.prog (clr (1 : Fin 247) ⨾ clr 2)) (gF S predLen) (io2 S 0 0) (2*(2*(S+1)+3)) := by
  let l := gF S predLen
  have h := XProg.VB.prim (.clear (1 : Fin 247)) (fun t => (gF_le_gE S predLen t).trans (gE_le hPS t))
  have h' : ∀ i, (Prim.lenT (.clear (1 : Fin 247)) l) i ≤ S := by
    intro i; simp only [Prim.lenT,Function.update_apply]; split_ifs
    · omega
    · exact (gF_le_gE S predLen i).trans (gE_le hPS i)
  have q := (Cert.ofVB h).seq (Cert.ofVB (XProg.VB.prim (.clear (2 : Fin 247)) h'))
  refine ⟨q.len.trans ?_,q.time.trans (by omega)⟩
  intro t
  simp only [Prim.lenT,Function.update_apply,l,gF,io2]
  split_ifs at * <;> simp_all <;> omega

private theorem regroup {k} (a b c d e : XProg k) {i o : Fin k → ℕ} {t : ℕ}
    (h : Cert (.seq (.seq a b) (.seq (.seq c d) e)) i o t) :
    Cert (.seq (.seq a (.seq b (.seq c d))) e) i o t := by
  exact ⟨h.len, by simpa only [XProg.timeBoundT,XProg.lenBoundT,Nat.add_assoc] using h.time⟩

theorem invalid {s : ℕ → ℕ} (hs : PolynomiallyBounded s) (hps : ∀ n, predLen ≤ s n) :
    ∃ T L : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded L ∧ ∀ n,
      Cert (@rkInvPT (reductionConfig n)) (gF (s n) predLen) (fun _ => L n) (T n) := by
  obtain ⟨m,hm,hw⟩ := reduction_public_workspace hs (PolynomiallyBounded.const 0)
  have ht := (reduction_public_resources hs (PolynomiallyBounded.const 0)).1
  obtain ⟨t,l,hT,hl,h⟩ := invalidTail_poly m hm
  refine ⟨fun n => 2*(2*(s n+1)+3)+timeBoundT (RedPubP.pubP (dims n)) (io2 (s n) 0 0)+t n,
    l,?_,hl,?_⟩
  · exact ((show PolynomiallyBounded (fun n => 2*(2*(s n+1)+3)) by key_poly).add ht).add hT
  intro n
  have p : Cert (RedPubP.pubP (dims n)) (io2 (s n) 0 0) (fun _ => m n) _ := ⟨hw n,le_rfl⟩
  have q := (clear12 (s n) (hps n)).seq p
  have tail := h n _ (fun _ => le_rfl)
  have hh := q.seq (show Cert _ _ _ _ from ⟨tail.2,tail.1⟩)
  exact regroup _ _ _ _ _ hh

/-- Storage tapes outside the VM frame may carry their previous polynomial lengths. -/
def MidBound (mid : ℕ → XProg 247) : Prop :=
  ∀ S : ℕ → ℕ, PolynomiallyBounded S → ∃ T M : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded M ∧
    ∀ n, ∃ a : Fin 247 → ℕ, Cert (mid n) (io2 (S n) predLen 0) a (T n) ∧
      RingInputs (M n) (dims n).N (dims n).K (a ∘ rkE) ∧ ∀ i, a i ≤ M n

theorem valid {mid : ℕ → XProg 247} (h : MidBound mid) {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    ∃ T L : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded L ∧
      ∀ n, Cert (@rkValidP (reductionConfig n) (mid n)) (io2 (s n) predLen 0) (fun _ => L n) (T n) := by
  obtain ⟨u,m,hu,hm,g⟩ := h s hs
  obtain ⟨t,l,ht,hl,f⟩ := SimCandidate.tail m hm
  refine ⟨_,_,hu.add ht,hm.max hl,?_⟩
  intro n
  obtain ⟨a,p,hi,ha⟩ := g n
  have q := (f n _ hi).frame rkE
  apply (p.seq q).mono le_rfl _ le_rfl
  intro i
  rcases embedF_cases rkE a (outputBounds (l n)) i with ⟨_,he⟩ | ⟨j,_,he⟩
  · exact he.trans_le ((ha i).trans (le_max_left ..))
  · apply he.trans_le
    apply le_trans _ (le_max_right ..)
    simp only [outputBounds]; split_ifs <;> omega

private theorem long (s : ℕ) (hps : predLen ≤ s) :
    Cert (.prog rkLongP) (gF s predLen) (fun _ => s) (rkLongP.tbC*(s+1)^rkLongP.tbD) := by
  have le := fun t => (gF_le_gE s predLen t).trans (gE_le hps t)
  exact ⟨Sym.lenBoundT_le_const rkLongP (by decide) le,
    ((Prog.timeBoundT_mono _ le).trans (Prog.timeBoundT_const_le _ _)).trans (Prog.timeBound_le _ (by decide) _)⟩

/-- The time and all physical workspace bounds of the complete two-test handler. -/
theorem handler {mid : ℕ → XProg 247} (h : MidBound mid) (s : ℕ → ℕ) (hs : PolynomiallyBounded s) :
    ∃ T L : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded L ∧
      ∀ n, Cert (@rkKeyPT (reductionConfig n) (mid n)) (io2 (s n) predLen 0) (fun _ => L n) (T n) := by
  let S n := max (s n) predLen
  have hS : PolynomiallyBounded S := hs.max (.const _)
  obtain ⟨v,lv,hv,hlv,fv⟩ := valid h hS
  obtain ⟨u,lu,hu,hlu,fu⟩ := invalid hS (fun n => le_max_right ..)
  let L n := max (max (lv n) (lu n)) (S n)
  let guard n := (20*predLen+210)*(2*S n+5)
  let Y n := (2*(S n+1)+3) + v n
  let Z n := rkLongP.tbC*(S n+1)^rkLongP.tbD
  have hg : PolynomiallyBounded guard := by dsimp [guard]; key_poly
  have hY : PolynomiallyBounded Y := by dsimp [Y]; key_poly
  have hZ : PolynomiallyBounded Z := by dsimp [Z]; key_poly
  refine ⟨fun n => guard n + (max (guard n+(max (Y n) (u n)+1)) (Z n)+1),L,?_,(hlv.max hlu).max hS,?_⟩
  · key_poly
  intro n
  have hps : predLen ≤ S n := le_max_right ..
  have h0 := (clear2 (S n) hps).seq (fv n)
  have y := h0.mono le_rfl (fun _ => (le_max_left ..).trans (le_max_left ..) : (fun _ : Fin 247 => lv n) ≤ fun _ => L n) le_rfl
  have z := (fu n).mono le_rfl (fun _ => (le_max_right ..).trans (le_max_left ..) : (fun _ : Fin 247 => lu n) ≤ fun _ => L n) le_rfl
  have eqChk := bounds_clrEqChkT hps (gF (S n) predLen) le_rfl
  have p : Cert (.prog (clr (2 : Fin 247) ⨾ rkEqChkT)) (gF (S n) predLen) (gF (S n) predLen) (guard n) :=
    ⟨eqChk.2,eqChk.1⟩
  have q := p.seq (Cert.ifBit 2 y z)
  have ql := (long (S n) hps).mono le_rfl (fun _ => le_max_right .. : (fun _ : Fin 247 => S n) ≤ fun _ => L n) le_rfl
  have gain := bounds_rkLeChkT hps (gF (S n) predLen) le_rfl
  have start : Cert (.prog rkLeChkT) (gF (S n) predLen) (gF (S n) predLen) (guard n) :=
    ⟨gain.2,gain.1⟩
  apply (start.seq (Cert.ifBit 2 q ql)).mono _ le_rfl le_rfl
  apply le_trans _ (io2_le_gF (S n) predLen)
  intro i
  simp only [io2]; split_ifs <;> first | exact le_max_left .. | exact le_rfl

end AdvancedEncryption.ExpLUT.Asymptotic.KeyReduction
