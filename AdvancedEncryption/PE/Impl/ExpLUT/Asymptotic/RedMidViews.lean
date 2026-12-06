import PE.Impl.ExpLUT.Asymptotic.RedViewCost
import PE.Impl.ExpLUT.Asymptotic.Reduction
import PE.Impl.ExpLUT.Asymptotic.VMTime
import PE.Impl.ExpLUT.Prog.RedKeyViewGlue

/-! The two parked ring-VM views and their register routing in the simulated key query. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.MidCost
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.RingVM SigabaNeo.Tape.RingVM.Handler
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.RedKeyMid AdvancedEncryption.ExpLUT.Prog.RedKeyC
open AdvancedEncryption.ExpLUT.Prog.KeyTime (Cert)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

noncomputable def capacity (D : Dims) (a b : ℕ) :=
  templateCap D (RedPubP.tmBase D) a b + templateCap D (RedChal.tmBase D) a b + 1

private theorem fields (D : Dims) (a b : ℕ) :
    let M := capacity D a b
    D.N*D.K ≤ M ∧ D.N ≤ M ∧ D.K ≤ M ∧ a ≤ M ∧ b ≤ M ∧ 1 ≤ M := by
  dsimp only [capacity,templateCap]; omega

noncomputable def parkedTime (D : Dims) (M : ℕ) (code : Code) :=
  (M+1)*(210*((2*M+1)*(4*M+12))) +
  vmTime M D.N D.K (fun _ => M) (instrTime M D.N D.K (fun _ => M)) code + 300*(2*M+3)

private theorem pubCert (n a b v1 v2 v3 la lb : ℕ)
    (hv1 : v1 ≤ capacity (dims n) a b) (hv2 : v2 ≤ capacity (dims n) a b)
    (hv3 : v3 ≤ capacity (dims n) a b) (ha : la ≤ capacity (dims n) a b) (hb : lb ≤ capacity (dims n) a b) :
    let D := dims n
    let M := capacity D a b
    Cert (ringIOS D.N D.K RedPubP.ra RedPubP.rb RedPubP.rOut RedPubP.r1 (RedPubP.tm D) (RedPubP.pubC D))
      (c1St (io2 la lb 0) v1 v2 v3) (c1St (io2 M 0 0) v1 v2 v3) (parkedTime D M (RedPubP.pubC D)) := by
  let D := dims n
  let M := capacity D a b
  obtain ⟨hnk,hn,hk,_,_,h1⟩ := fields D a b
  have cap (r : Fin 200) : RedPubP.tm D r ≤ M := (pub_cap D a b r).trans (by dsimp only [M,capacity]; omega)
  have cls := (RedPubP.pokB_spec hnk le_rfl le_rfl (RedPubP.pubC D) (RedPubP.pokB_pubC D)).1
  have eqb : RedPubP.pBf M M M = (fun _ => M) := by funext r; simp [RedPubP.pBf]
  rw [eqb] at cls
  apply c1_bounds_ringIOS (ra := RedPubP.ra) (rb := RedPubP.rb) hnk hk hn (by decide) RedPubP.rOut RedPubP.r1 (by decide) (by decide) (RedPubP.tm D) (RedPubP.pubC D) (fun _ => M) cls la lb M ha hb
    (fun r _ _ _ => cap r) _ le_rfl (fun _ => le_rfl) _ _ _ hv1 hv2 hv3
    (@pub_uses1 (reductionConfig n)) (@pub_uses2 (reductionConfig n)) (@pub_uses3 (reductionConfig n))
    (by decide) (by decide) (by decide)
  change D.N*D.K-1+1 ≤ M
  dsimp only [M,capacity,templateCap]
  omega

private theorem chalCert (n a b v1 v2 v3 la lb : ℕ)
    (hv1 : v1 ≤ capacity (dims n) a b) (hv2 : v2 ≤ capacity (dims n) a b)
    (hv3 : v3 ≤ capacity (dims n) a b) (ha : la ≤ capacity (dims n) a b) (hb : lb ≤ capacity (dims n) a b) :
    let D := dims n
    let M := capacity D a b
    Cert (ringIOS D.N D.K RedChal.ra RedChal.rb SigabaNeo.Tape.RingVM.Hash.xOut RedChal.r1 (RedChal.tm D) (RedChal.chalC D))
      (c1St (io2 la lb 0) v1 v2 v3) (c1St (io2 M 0 0) v1 v2 v3) (parkedTime D M (RedChal.chalC D)) := by
  let D := dims n
  let M := capacity D a b
  obtain ⟨hnk,hn,hk,_,_,h1⟩ := fields D a b
  have cap (r : Fin 200) : RedChal.tm D r ≤ M := (chal_cap D a b r).trans (by dsimp only [M,capacity]; omega)
  have cls := (RedChal.okB_spec hnk le_rfl le_rfl (RedChal.chalC D) (RedChal.okB_chalC D)).1
  have eqb : RedChal.Bf M M M = (fun _ => M) := by funext r; simp [RedChal.Bf]
  rw [eqb] at cls
  apply c1_bounds_ringIOS (ra := RedChal.ra) (rb := RedChal.rb) hnk hk hn (by decide) SigabaNeo.Tape.RingVM.Hash.xOut RedChal.r1 (by decide) (by decide) (RedChal.tm D) (RedChal.chalC D) (fun _ => M) cls la lb M ha hb
    (fun r _ _ _ => cap r) _ le_rfl (fun _ => le_rfl) _ _ _ hv1 hv2 hv3
    (@chal_uses1 (reductionConfig n)) (@chal_uses2 (reductionConfig n)) (@chal_uses3 (reductionConfig n))
    (by decide) (by decide) (by decide)
  change D.N*D.K-1+1 ≤ M
  dsimp only [M,capacity,templateCap]
  omega

def out (a b M : ℕ) (t : Fin 247) := if t = tCt then M else if t = tMpk then M else if t = tSig then a else if t = tC then b else 0
private theorem enter (a b M : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    Cert (.prog m1InP) (io2 (R := 245) a b 0) (c1St (io2 (R := 245) (a) 0 0) 0 (a) b)
      (3 * (2 * (M + 3) + 5)) := by
  have hl : ∀ t, io2 (R := 245) a b 0 t ≤ M := by
    intro t; simp only [io2]; split_ifs <;> omega
  refine ⟨fun t => ?_, (c1CX_bounds m1InP (by simp [m1InP, c1CX]) _ _ hl).2⟩
  simp only [m1InP, XProg.lenBoundT, Prog.lenBoundT, Prim.lenT, c1St]
  by_cases a1 : t = tWd sR1 <;> by_cases a2 : t = tWd sR2 <;> by_cases a3 : t = tWd sR3 <;>
    by_cases b0 : t = 0 <;> by_cases b1 : t = 1 <;>
    simp_all [Function.update_apply, c1_io2_0, c1_io2_1, c1_io2_o, sR1, sR2, sR3, tWd, tC, tSig]

private theorem route (a b M : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    Cert (.prog m1MidP) (c1St (io2 (R := 245) (M) 0 0) 0 (a) b)
      (c1St (io2 (R := 245) (a) 1 0) (M) (a) b)
      (3 * (2 * (M + 3) + 5)) := by
  have hl : ∀ t, c1St (io2 (R := 245) (M) 0 0) 0 (a) b t ≤ M := by
    intro t; simp only [c1St, Function.update_apply, io2]
    split_ifs <;> omega
  refine ⟨fun t => ?_, (c1CX_bounds m1MidP (by simp [m1MidP, c1CX]) _ _ hl).2⟩
  simp only [m1MidP, XProg.lenBoundT, Prog.lenBoundT, Prim.lenT, c1St]
  by_cases a1 : t = tWd sR1 <;> by_cases a2 : t = tWd sR2 <;> by_cases a3 : t = tWd sR3 <;>
    by_cases b0 : t = 0 <;> by_cases b1 : t = 1 <;>
    simp_all [Function.update_apply, c1_io2_0, c1_io2_1, c1_io2_o, sR1, sR2, sR3, tWd, tMpk, tSig]

private theorem leave (a b M : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    Cert (.prog m1OutP) (c1St (io2 (R := 245) (M) 0 0) (M) (a) b) (out a b M)
      (2 * (2 * (M + 2) + 5)) := by
  have hl : ∀ t, c1St (io2 (R := 245) (M) 0 0) (M) (a) b t ≤ M := by
    intro t; simp only [c1St, Function.update_apply, io2]
    split_ifs <;> omega
  refine ⟨fun t => ?_, (c1CX_bounds m1OutP (by simp [m1OutP, c1CX]) _ _ hl).2⟩
  simp only [m1OutP, XProg.lenBoundT, Prog.lenBoundT, Prim.lenT, c1St, out]
  by_cases a1 : t = tWd sR1 <;> by_cases a2 : t = tWd sR2 <;> by_cases a3 : t = tWd sR3 <;>
    by_cases b0 : t = 0 <;> by_cases b1 : t = 1 <;> by_cases b4 : t = tCt <;>
    simp_all [Function.update_apply, c1_io2_0, c1_io2_1, c1_io2_o, sR1, sR2, sR3, tWd, tMpk, tSig, tCt, tC]


noncomputable def clock (D : Dims) (M : ℕ) :=
  3*(2*(M+3)+5)+(parkedTime D M (RedPubP.pubC D) +
  (3*(2*(M+3)+5)+(parkedTime D M (RedChal.chalC D)+2*(2*(M+2)+5))))

theorem views (n a b : ℕ) :
    let M := capacity (dims n) a b
    Cert (@m1P (reductionConfig n)) (io2 a b 0) (out a b M) (clock (dims n) M) := by
  obtain ⟨_,_,_,ha,hb,h1⟩ := fields (dims n) a b
  exact (enter a b _ ha hb).seq ((pubCert n a b 0 a b a 0 (by omega) ha hb ha (by omega)).seq
    ((route a b _ ha hb).seq ((chalCert n a b _ a b a 1 le_rfl ha hb ha h1).seq (leave a b _ ha hb))))

theorem polynomial_capacity {a b : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => capacity (dims n) (a n) (b n)) :=
  ((polynomial_cap polynomial_public_base ha hb).add (polynomial_cap polynomial_challenge_base ha hb)).add (.const 1)

theorem polynomial_clock {a b : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => clock (dims n) (capacity (dims n) (a n) (b n))) := by
  let M n := capacity (dims n) (a n) (b n)
  have hm : PolynomiallyBounded M := polynomial_capacity ha hb
  have hp := polynomial_ring_vm polynomial_degree polynomial_modulusBits hm (fun n => (fields _ (a n) (b n)).1)
    (fun n => (fields _ (a n) (b n)).2.1) (fun n => (fields _ (a n) (b n)).2.2.1)
  have hp' := hp (RedPubP.pubC Dc)
  have hc' := hp (RedChal.chalC Dc)
  change PolynomiallyBounded (fun n => clock (dims n) (M n))
  simp only [clock,parkedTime,show ∀ n, RedPubP.pubC (dims n) = RedPubP.pubC Dc from fun _ => rfl,
    show ∀ n, RedChal.chalC (dims n) = RedChal.chalC Dc from fun _ => rfl]
  exp_poly

private theorem parked_size (N K : ℕ) (a b o u : Fin 200) (f : Fin 200 → ℕ) (c : Code) :
    (ringIOS N K a b o u f c).size ≤ (ringIO1 N K a b o u f c).size +
      (XProg.prog parkP).size + (XProg.prog unparkP).size + (XProg.prog (postS o)).size := by
  simp only [ringIOS, ringIO1, XProg.size_seq]; omega

theorem polynomial_view_states : PolynomiallyBounded (fun n => (@m1P (reductionConfig n)).size) := by
  have pub := reduction_public_states.add (.const (XProg.prog parkP).size)
    |>.add (.const (XProg.prog unparkP).size) |>.add (.const (XProg.prog (postS RedPubP.rOut)).size)
  have chal := reduction_challenge_states.add (.const (XProg.prog parkP).size)
    |>.add (.const (XProg.prog unparkP).size) |>.add (.const (XProg.prog (postS Hash.xOut)).size)
  apply ((PolynomiallyBounded.const (XProg.prog m1InP).size).add
    (pub.add ((PolynomiallyBounded.const (XProg.prog m1MidP).size).add
      (chal.add (.const (XProg.prog m1OutP).size))))).mono_of_le
  intro n
  unfold m1P
  simp only [XProg.size_seq]
  exact Nat.add_le_add_left (Nat.add_le_add (parked_size ..)
    (Nat.add_le_add_left (Nat.add_le_add_right (parked_size ..) _) _)) _

end AdvancedEncryption.ExpLUT.Asymptotic.MidCost
