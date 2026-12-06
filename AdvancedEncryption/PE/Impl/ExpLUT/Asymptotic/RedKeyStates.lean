import PE.Impl.ExpLUT.Asymptotic.RedKeyBranches
import PE.Impl.ExpLUT.Prog.RedKeySimSize

/-! Sizes of the compiled key reduction, guarding tests, and simulated-key suffix. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.KeyReduction
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime AdvancedEncryption.ExpLUT.Prog.RedKeyM
open AdvancedEncryption.ExpLUT.Prog.RedKeyMid AdvancedEncryption.ExpLUT.Prog.RedKeyT AdvancedEncryption.PE.Generic

set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

private theorem compiled {f : ℕ → Code} (h : PolynomiallyBounded (fun n => codeWeight (f n))) :
    PolynomiallyBounded (fun n => (MVM.compile (f n)).size) :=
  .mono_of_le ((PolynomiallyBounded.const 100000).mul h) fun n => size_compile_weight (f n)

private theorem gatherB_bound (D : Dims) (I : ℕ) (sizes : TrySizeInputs D I) :
    codeWeight (gatherC D.N D.K (bRowIdx D)) ≤ D.K*(3*I*(D.N*D.K)+6)+2 := by
  have raw := weight_gatherC D.N D.K I (bRowIdx D) (by
    intro j hj; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
    exact (Enum.index_lt x).le.trans sizes.source)
  simpa only [bRowIdx,List.length_map,List.length_ofFn] using raw

noncomputable def uStates (D : Dims) (I : ℕ) :=
  ((setting D).E.W*(9*D.K+3*(2*D.N)+101)+1) + (D.K*(3*I*(D.N*D.K)+6)+2) +
    3*(D.N*D.K)+3*bhPrefixLength D+3*(setting D).E.W+3*D.K+300

private theorem u_weight (D : Dims) (I : ℕ) (sizes : TrySizeInputs D I) :
    codeWeight (uC D) ≤ uStates D I := by
  have hr := wtURowsC D.K (2*D.N) (rowExponent D) (List.ofFn fun i : Fin (setting D).E.W => i.val)
    (fun i _ => (rowExponent_lt D i).le)
  rw [List.length_ofFn] at hr
  exact wtUC_of D _ _ hr (gatherB_bound D I sizes)

noncomputable def tryStates (D : Dims) (B I : ℕ) :=
  (3*B+3*(D.K-B)+3*D.N+4*(D.N*D.K)+3*nPI D+120) +
    (keyDigitsBudget D I + uStates D I + (I*(3*I*(D.N*D.K)+6)+5) + 3*I+3*I +
    (D.K+3*D.N+3*B+3*(D.K-B)+3*I+3*codecSize (keyEnc D)+119)+200)

private theorem try_weight (D : Dims) (B r I : ℕ) (h : TrySizeInputs D I) :
    codeWeight (rkTryC D B r) ≤ tryStates D B I := by
  have ha := weight_assembleC D
  have hA : codeWeight (assembleC D) ≤ I*(3*I*(D.N*D.K)+6)+5 := by
    apply ha.trans; gcongr
    · exact h.output
    · exact h.assembly
  have wt := wtSimTry_of D B r _ _ _ (weight_keyDigitsC D I h.toPublicSizeInputs) (u_weight D I h) hA
  apply Nat.add_le_add (weight_candidateC D B) (wt.trans ?_)
  gcongr
  · exact h.digits
  · exact h.candidate
  · exact h.candidate

private theorem polynomial_try_weight :
    PolynomiallyBounded (fun n => codeWeight (rkTryC (dims n) (boxBits n) (acceptRadius n))) := by
  apply PolynomiallyBounded.mono_of_le (g := fun n => tryStates (dims n) (boxBits n) (tableBound (dims n))) _
    (fun n => try_weight _ _ _ _ (tableBounds _))
  have hn := polynomial_degree
  have hk := polynomial_modulusBits
  have hi := table_poly
  have hpi := polynomial_nPI
  have hB := polynomial_boxBits
  have hE := Candidate.polynomial_encoding
  have w n : (setting (dims n)).E.W = 2^22 := rfl
  have b n : (dims n).b = 22 := rfl
  have hprefix : PolynomiallyBounded (fun n => bhPrefixLength (dims n)) :=
    .mono_of_le (table_poly.mul (hn.mul hk)) fun n => Nat.mul_le_mul_right _ (tableBounds _).source
  have ho : PolynomiallyBounded (fun n => mpkDOffset (dims n)) :=
    .mono_of_le (KeyEval.polynomial_budget (PolynomiallyBounded.const 0)) fun n =>
      (Nat.sub_le (codecSize (mpkEnc (dims n))) _).trans (KeyEval.budget_bounds _ 0).2.1
  simp only [tryStates,keyDigitsBudget,publicRowBudget,publicPositiveBudget,publicNegativeBudget,
    publicGatherBudget,uStates,w,b]
  key_poly

theorem tail_size : PolynomiallyBounded (fun n => (rkTailP (dims n) (boxBits n) (acceptRadius n)).size) := by
  have hw := compiled polynomial_try_weight
  have hc := (polynomial_nPI.mul polynomial_degree).mul polynomial_boxBits
  have hcoins : PolynomiallyBounded (fun n => (KeyCore.sampleP (nPI (dims n)*(dims n).N*boxBits n)).size) :=
    .mono_of_le (((PolynomiallyBounded.const 195).mul hc).add (.const 1108)) fun _ =>
      KeyCore.size_sampleP _ _ Nat.lt_two_pow_self
  simp only [rkTailP,XProg.size_seq]
  key_poly

private theorem enter_size (N K : ℕ) :
    (XProg.frame rkE (.prog (MVM.IO.pre N K (fun _ => 0)))).size ≤ 72+(36+105*(36+60*(N*K+N+K))) := by
  have hp := MVM.IO.size_setList_le (MVM.enc N K (fun _ => List.replicate 0 false)) MVM.IO.preTapes
    (N*K+N+K) (fun t _ => by simp only [MVM.enc,MVM.encX]; split_ifs <;> simp <;> omega)
  have lp : MVM.IO.preTapes.length ≤ 105 := (List.length_filter_le _ _).trans_eq List.length_finRange
  have hp' := Nat.mul_le_mul_right (36+60*(N*K+N+K)) lp
  simp only [MVM.IO.pre, XProg.size, Prog.size, Prim.pad]; omega

theorem polynomial_enter : PolynomiallyBounded (fun n => (@midEnter (reductionConfig n)).size) :=
  .mono_of_le (g := fun n => 72+(36+105*(36+60*((dims n).N*(dims n).K+(dims n).N+(dims n).K))))
    (by have hn := polynomial_degree; have hk := polynomial_modulusBits; key_poly) fun _ => enter_size _ _

private theorem m2_bound (D : Dims) (z : ℕ) :
    codeWeight (.seq (natC 6 rB1 z) (.seq (.cp 0 2) (.seq (.app 0 6) (keyPrepareC D)))) ≤
      (3*z+1)+(2+keyPrepareBudget D) := by
  have a := weight_natC 6 rB1 z
  have b := weight_keyPrepareC D
  simp only [codeWeight]; omega

theorem polynomial_m2 : PolynomiallyBounded (fun n => (onM (@m2C (reductionConfig n))).size) := by
  apply compiled
  let budget n := KeyEval.budget (dims n) 0
  have hm : PolynomiallyBounded budget := KeyEval.polynomial_budget (.const 0)
  apply PolynomiallyBounded.mono_of_le (g := fun n => (3*budget n+1)+(2+(18*budget n+3*budget n+budget n+2^20+49))) (by key_poly)
  intro n
  have cap := KeyEval.budget_bounds (dims n) 0
  apply (m2_bound (dims n) _).trans
  dsimp only [keyPrepareBudget]
  gcongr
  · exact cap.2.2.1
  · exact cap.2.1
  · exact cap.2.2.1
  · exact cap.2.2.2.2

open RedKeyPkt
/-- The exact reduction middle selected by the family handler. -/
noncomputable def packetMid (n : ℕ) : XProg 247 :=
  @mid (reductionConfig n) (@pkOf (reductionConfig n) (pktC (dims n)))

theorem middle_size
    (h1 : PolynomiallyBounded (fun n => (@m1P (reductionConfig n)).size))
    (h3 : PolynomiallyBounded (fun n => codeWeight (@pkOf (reductionConfig n) (pktC (dims n)))))
    (hs : PolynomiallyBounded (fun n => codeWeight (simKeyC (dims n))))
    (hx : PolynomiallyBounded (fun n => codeWeight (setXC (dims n)))) :
    PolynomiallyBounded (fun n => (packetMid n).size) := by
  have he := polynomial_enter
  have h2 := polynomial_m2
  have hp : PolynomiallyBounded (fun n => (onM (@pkOf (reductionConfig n) (pktC (dims n)))).size) := compiled h3
  have hsk : PolynomiallyBounded (fun n => (onM (simKeyC (reductionConfig n).D)).size) := compiled hs
  have hxc : PolynomiallyBounded (fun n => (onM (setXC (reductionConfig n).D)).size) := compiled hx
  simp only [packetMid,mid,XProg.size_seq]
  key_poly

private theorem invalid_size :
    PolynomiallyBounded (fun n => (@rkInvPT (reductionConfig n)).size) := by
  have hp : PolynomiallyBounded (fun n => (RedPubP.pubP (reductionConfig n).D).size) := reduction_public_states
  have hn : PolynomiallyBounded (fun n => (natP (1 : Fin 247) 2 (codecSize (keyEnc (reductionConfig n).D))).size) :=
    .mono_of_le (((PolynomiallyBounded.const 195).mul Candidate.polynomial_encoding).add (.const 36))
      fun n => size_natP_le _ _ _ _ Nat.lt_two_pow_self
  simp only [rkInvPT,rkInvP,XProg.size_seq]
  key_poly

theorem handler_size {mid : ℕ → XProg 247} (hm : PolynomiallyBounded (fun n => (mid n).size)) :
    PolynomiallyBounded (fun n => (@rkKeyPT (reductionConfig n) (mid n)).size) := by
  have ht := tail_size
  have hu := invalid_size
  simp only [rkKeyPT,rkKeyOfT,rkValidP,XProg.size_seq,XProg.size_frame,XProg.size_ifBit,
    show ∀ n, (reductionConfig n).D = dims n from fun _ => rfl,
    show ∀ n, (reductionConfig n).bits = boxBits n from fun _ => rfl,
    show ∀ n, (reductionConfig n).radius = acceptRadius n from fun _ => rfl]
  key_poly

theorem resources (midProof : MidBound packetMid) (sizeProof : PolynomiallyBounded (fun n => (packetMid n).size)) :
    KeyResources := by
  obtain ⟨t,l,ht,hl,h⟩ := handler midProof keyStateBits polynomial_key_state
  exact ⟨handler_size sizeProof, .mono_of_le ht fun n => (h n).time,
    l,hl,fun n i => (h n).len i⟩

end AdvancedEncryption.ExpLUT.Asymptotic.KeyReduction
