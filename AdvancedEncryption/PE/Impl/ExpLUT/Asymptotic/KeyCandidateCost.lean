import PE.Impl.ExpLUT.Asymptotic.KeyStates
import PE.Impl.ExpLUT.Asymptotic.KeyAcceptCost
import PE.Impl.ExpLUT.Prog.KeyTimeInvalid
import PE.Impl.ExpLUT.Prog.RedKeyTCand

/-! Resources of the fair-coin candidate decoder, key attempt and output packing. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.MVM SigabaNeo.Encode
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime
open AdvancedEncryption.RingBTVW.Prog

set_option maxHeartbeats 1000000

namespace Candidate

abbrev input (M N K : ℕ) : Fin 105 → ℕ := layout M N K (fun _ => M)

theorem weakenInputs {M L N K : ℕ} {a : Fin 105 → ℕ} (h : RingInputs M N K a) (le : M ≤ L) :
    RingInputs L N K a :=
  ⟨fun i => (h.top i).trans le, h.ring.trans le, h.dimension.trans le, h.width.trans le,
   h.templateK, h.templateN, h.zeros, h.ones⟩

theorem sample {M N K count : ℕ} (h : RingInputs M N K (input M N K))
    (hc : count ≤ M) (hM : 1 ≤ M) :
    Cert (KeyCore.sampleP count) (input M N K) (input M N K)
      ((2 * (M + 1) + 3) + (bCoins count).T 0 M) := by
  let a0 := Function.update (input M N K) (tR rCoin) 0
  have hp := Cert.ofVB (XProg.VB.prim (.clear (tR rCoin)) h.top)
  have hi := update_top _ M h.top (tR rCoin) 0 (Nat.zero_le _)
  have hq : VB (.frame KeyCore.coinFrame (coinsF count)) a0 ((bCoins count).T 0 M) (input M N K) := by
    apply vb_smp KeyCore.coinFrame (atbb_coinsF count) (x := 0) (S := M)
    · simp [a0, KeyCore.coinFrame]
    · intro j _; exact hi _
    · exact max_le hM hc
    · change 0 + count * 1 ≤ M; omega
    · intro j hj
      fin_cases j <;> simp_all [KeyCore.coinFrame, input, layout, bCoins, Bnd.count, bCoin]
    · intro t
      by_cases ht : t = tR rCoin
      · subst t; simp [a0]
      · simp [a0, Function.update_of_ne ht]
  exact hp.seq (Cert.ofVB hq)

noncomputable def candidateRegs (D : Dims) (B M : ℕ) (a : Fin 105 → ℕ) : Fin 64 → ℕ :=
  let b := fun r => candidateInitResult D B M a (tR r)
  let L := nPI D * (D.N * D.K)
  Function.update (Function.update (decodeQueueBase M b) rDq L) 9 L

def candidateTime (D : Dims) (M : ℕ) : ℕ :=
  (5 + (32*M+1))*(2*M+5) + (RedKeyT.decQT M D.N D.K D.N (nPI D) + (2*M+5))

theorem decode (D : Dims) (B M : ℕ) (a : Fin 105 → ℕ) (h : RingInputs M D.N D.K a)
    (hB : B ≤ D.K) (hM : 1 ≤ M) (hW : ((candidateInitOps D B).map (fun x => x.2.weightBound)).sum ≤ M)
    (hsize : nPI D * (D.N * D.K) ≤ M) :
    let b := candidateRegs D B M a
    Cert (MVM.compile (candidateC D B)) a (layout M D.N D.K b) (candidateTime D M) ∧
    RingInputs M D.N D.K (layout M D.N D.K b) ∧ b rB1 = 1 ∧ b rZ = D.N * D.K := by
  let ai := candidateInitResult D B M a
  let b := fun r => ai (tR r)
  let L := nPI D * (D.N * D.K)
  have hi := candidateInitResult_inputs D B M D.N D.K a h hM hW
  have hbi := layout_inputs M D.N D.K b (fun r => hi.top (tR r)) hi.ring hi.dimension hi.width
  have hqout := (decodeQueueBase_inputs M D.N D.K b hbi).update_layout rDq L hsize
  have hc := (candidateInitResult_constants D B M a)
  have fields := candidateDelivery_constants M L b
  refine ⟨?_, hqout.update_layout 9 L hsize, fields.1.trans hc.1, fields.2.trans hc.2⟩
  have tight := RedKeyT.rktCandidateC D B M a h hM hW hB h.ring hsize
  apply tight.mono le_rfl le_rfl
  unfold RedKeyT.candT candidateTime
  have maxWeight := templateTimeWeight_le (candidateInitOps D B)
  gcongr
  omega

theorem pack {M N K : ℕ} (b : Fin 64 → ℕ) (h : RingInputs M N K (layout M N K b)) :
    Cert (.seq (MVM.compile packKeyC) (.prog MVM.IO.post)) (layout M N K b)
      (outputBounds (2*M)) ((2*(2*M)+5) + appendAllowance (2*M) + 107*(2*(2*M)+5)) := by
  have le : M ≤ 2*M := by omega
  have hi := layout_lift_inputs _ _ _ _ b le h
  have h14 : b 14 ≤ M := by simpa using h.top (tR 14)
  have h19 : b 19 ≤ M := by simpa using h.top (tR 19)
  have sum : b 14 + b 19 ≤ 2*M := by omega
  have p := (compile_packKeyC (2*M) N K b hi sum).mono (layout_lift _ _ _ _ b le) le_rfl le_rfl
  have ph := hi.update_layout 0 (b 14+b 19) sum
  have post := cert_vmPost (2*M) (layout (2*M) N K (packedResult b)) ph.top
  have he : layout (2*M) N K (packedResult b) 41 = b 14+b 19 := by change packedResult b 0 = _; simp [packedResult]
  rw [he] at post
  exact (p.seq post).mono le_rfl (outputBounds_mono sum) le_rfl

@[fun_prop] theorem polynomial_encoding : PolynomiallyBounded (fun n => codecSize (keyEnc (dims n))) := by
  apply PolynomiallyBounded.mono_of_le (table_poly.mul (polynomial_degree.mul polynomial_modulusBits))
  intro n
  exact Nat.mul_le_mul_right _ (tableBounds _).output

@[fun_prop] theorem polynomial_acceptClock {M : ℕ → ℕ} (h : PolynomiallyBounded M) :
    PolynomiallyBounded (fun n => acceptClock (dims n) (boxBits n) (M n)) := by
  have q (n : ℕ) : (Enum.list (α := PIdxD (dims n))).length = nPI (dims n) := rfl
  simp only [acceptClock, RedKeyT.accT, RedKeyT.boxFT, RedKeyT.boxBT, RedKeyT.mvT,
    RedKeyT.tstT, RedKeyT.tstLT, RedKeyT.tstBT, acceptInitTime, radiusTime, repeatAppendTime,
    appendAllowance, moveAllowance, testTime, testLoopTime, testDigitTime, operationBound,q]
  fun_prop

noncomputable def work (D : Dims) (B m : ℕ) :=
  m + ((candidateInitOps D B).map (fun x => x.2.weightBound)).sum +
    nPI D*(D.N*D.K) + nPI D*D.N*B + nPI D + codecSize (keyEnc D) + 1

@[fun_prop] theorem polynomial_work {M : ℕ → ℕ} (hm : PolynomiallyBounded M) :
    PolynomiallyBounded (fun n => work (dims n) (boxBits n) (M n)) := by
  simp only [work,candidateInitWeight]; fun_prop

def sampleTime (count M : ℕ) := (2*(M+1)+3)+(bCoins count).T 0 M

@[fun_prop] theorem polynomial_sampleTime {M c : ℕ → ℕ} (hm : PolynomiallyBounded M)
    (hc : PolynomiallyBounded c) : PolynomiallyBounded (fun n => sampleTime (c n) (M n)) := by
  change PolynomiallyBounded (fun n => (2*(M n+1)+3)+countT (c n) 1 0 tCoin 0 (M n))
  simp only [countT,tCoin]; fun_prop

@[fun_prop] theorem polynomial_candidateTime {M : ℕ → ℕ} (hm : PolynomiallyBounded M) :
    PolynomiallyBounded (fun n => candidateTime (dims n) (M n)) := by
  simp only [candidateTime,RedKeyT.decQT,RedKeyT.decQBT,RedKeyT.decT,decodeBodyTime,
    moveAllowance,appendAllowance,operationBound]; fun_prop

/-- The ordinary and simulated key machines share sample, decode, and pack even when their attempts differ. -/
noncomputable def suffix (attempt : ℕ → Code) (n : ℕ) : XProg 105 :=
  .seq (.seq (KeyCore.sampleP (nPI (dims n)*(dims n).N*boxBits n))
    (MVM.compile (.seq (candidateC (dims n) (boxBits n)) (attempt n))))
    (.seq (MVM.compile packKeyC) (.prog MVM.IO.post))

/-- A post-decoding attempt receives the real flag and zero-register bounds. It may grow the
workspace, and must restore the four physical VM templates before packing. -/
def AttemptBound (attempt : ℕ → Code) : Prop :=
  ∀ M : ℕ → ℕ, PolynomiallyBounded M → ∃ T L : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded L ∧
    ∀ n (b : Fin 64 → ℕ), RingInputs (M n) (dims n).N (dims n).K (layout (M n) (dims n).N (dims n).K b) →
    b rB1 = 1 → b rZ ≤ (dims n).N*(dims n).K → ∃ c : Fin 64 → ℕ,
      Cert (MVM.compile (attempt n)) (layout (M n) (dims n).N (dims n).K b)
        (layout (L n) (dims n).N (dims n).K c) (T n) ∧
      RingInputs (L n) (dims n).N (dims n).K (layout (L n) (dims n).N (dims n).K c)

theorem polynomial_suffix {attempt : ℕ → Code} (ha : AttemptBound attempt) (M : ℕ → ℕ) (hm : PolynomiallyBounded M) :
    ∃ T L : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded L ∧ ∀ n a,
      RingInputs (M n) (dims n).N (dims n).K a →
      Cert (suffix attempt n) a (outputBounds (L n)) (T n) := by
  let m n := work (dims n) (boxBits n) (M n)
  have hmw : PolynomiallyBounded m := polynomial_work hm
  obtain ⟨t,l,ht,hl,attemptProof⟩ := ha m hmw
  let count n := nPI (dims n)*(dims n).N*boxBits n
  have hcnt : PolynomiallyBounded count := by dsimp [count]; fun_prop
  refine ⟨fun n => (sampleTime (count n) (m n) + (candidateTime (dims n) (m n)+t n))+
    ((2*(2*l n)+5) + appendAllowance (2*l n) + 107*(2*(2*l n)+5)), fun n => 2*l n, ?_, by fun_prop, ?_⟩
  · simp only [appendAllowance]; fun_prop
  intro n a h
  have hm0 : M n ≤ m n := by dsimp [m,work]; omega
  have h1 : 1 ≤ m n := by dsimp [m,work]; omega
  have hcnt' : count n ≤ m n := by dsimp [m,count,work]; omega
  have h' := weakenInputs h hm0
  let i := input (m n) (dims n).N (dims n).K
  have enter : a ≤ i := le_layout _ _ _ _ a h'.top h'.templateK h'.templateN h'.zeros.le h'.ones (fun r => h'.top _)
  have hi := layout_inputs (m n) (dims n).N (dims n).K (fun _ => m n) (fun _ => le_rfl) h'.ring h'.dimension h'.width
  have ps := sample hi hcnt' h1
  obtain ⟨p,hb,hbit,hzero⟩ := decode (dims n) (boxBits n) (m n) i hi (key_bounds n).2.1 h1
    (by dsimp [m,work]; omega) (by dsimp [m,work]; omega)
  obtain ⟨c,pa,hc⟩ := attemptProof n _ hb hbit hzero.le
  exact ((ps.seq (p.seq pa)).seq (pack c hc)).mono enter le_rfl le_rfl

end Candidate
end AdvancedEncryption.ExpLUT.Asymptotic
