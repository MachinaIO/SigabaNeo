import PE.Impl.ExpLUT.Asymptotic.ScaledCertificate
import PE.Impl.ExpLUT.Asymptotic.RedMidReference
import PE.Impl.ExpLUT.Asymptotic.RedMidWidths
import PE.Impl.ExpLUT.Asymptotic.RedMidExit

/-! The complete four checked register computations of the simulated key evaluator. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.MidCost
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime
open AdvancedEncryption.ExpLUT.Prog.RedKeyM AdvancedEncryption.ExpLUT.Prog.RedKeyMid
open AdvancedEncryption.ExpLUT.Prog.RedKeyC AdvancedEncryption.ExpLUT.Prog.RedKeyC4
open ResourceScale
set_option maxRecDepth 32000
set_option maxHeartbeats 1600000

private theorem post_code (n b : ℕ) (hb : 0 < b) (h : literalBudget n ≤ b) :
    ACRealizes b c4AcP (sePostMC (dims n).mb) :=
  .s (.nat _ _ _ _ ((literals n).2.2.2.trans (h.trans (base_le _ _ hb (by decide))))) (.c _)

private theorem setup_code (n b : ℕ) (hb : 0 < b) (h : literalBudget n ≤ b) :
    ACRealizes b c4AcX (setXC (dims n)) := by
  obtain ⟨hn,hh,ht,_⟩ := literals n
  have h1 : RedKeyMid.nB (dims n) ≤ lift b (2^98) := hn.trans (h.trans (base_le _ _ hb (by decide)))
  have h2 : RedKeyMid.nH (dims n) ≤ lift b (2^98) := hh.trans (h.trans (base_le _ _ hb (by decide)))
  have h3 : 2^(dims n).b*(dims n).mb ≤ lift b (2^22*(3*2^40+408)) := ht.trans (h.trans (base_le _ _ hb (by decide)))
  unfold setXC readFieldC c4AcX
  exact .s (.c _) (.s (.c _) (.s (.c _) (.s (.c _) (.s (.c _) (.s (.c _) (.s (.s (.c _)
    (.s (.nat _ _ _ _ h1) (.s (.c _) (.s (.nat _ _ _ _ h2) (.c _)))))
    (.nat _ _ _ _ h3)))))))

noncomputable def finalStages (D : Dims) : XProg 247 :=
  .seq (onM (simKeyC D)) <| .seq (.prog midLd14) <| .seq (onM (setXC D)) <|
  .seq (onM simXC) (.prog midFin)

def finalTime (b : ℕ) :=
  let M := lift b (2^160)
  (acClock (.c seLoopKC) M+acClock c4AcP M)+(1*(2*(M+1)+5)+
      (acClock c4AcX M+(acClock (.c simXC) M+7*(2*(M+7)+5))))

private theorem bound_after {M N K n k b} (d : Dimensions b M N K n k) {E : List ℕ}
    (top : topL E M = true) :
    ∀ i, layout (lift b M) n k (bx (box b E)) i ≤ lift b M :=
  (d.inputs fun i => by rw [bx_box]; exact mono d.positive (topL_sound top i)).top

private theorem reload_vector (b : ℕ) :
    Function.update (bx (box b Reference.e2)) 14 (lift b (2^102)) = bx (box b Reference.reloaded) := by
  funext r
  rw [bx_box,show bx Reference.reloaded = Function.update (bx Reference.e2) 14 (2^102) from
    bx_set Reference.e2 Reference.e2_len (14 : Fin 64) (2^102)]
  by_cases hr : r=14
  · subst r; simp only [Function.update_self]
  · simp only [Function.update_of_ne hr,bx_box]

theorem evaluate (n b : ℕ) (d : Dimensions b (2^160) (2^24) (2^16) (dims n).N (dims n).K)
    (h : literalBudget n ≤ b) (x : Fin 64 → ℕ) (hx : x ≤ bx (box b Reference.entry))
    (g : Fin 247 → ℕ) (gcap : ∀ t, g t ≤ lift b (2^160)) (key : g tMpk ≤ lift b (2^102)) :
    let M := lift b (2^160)
    Cert (finalStages (dims n)) (c3S (layout M (dims n).N (dims n).K x) g)
      (returned M (dims n).N (dims n).K) (finalTime b) := by
  have p1 := c4_cert d (.c seLoopKC) Reference.check1 Reference.boxes1 x hx
  have p2 := c4_cert d (post_code n b d.positive h) Reference.check2 Reference.boxes2 _ le_rfl
  have p3 := loadKey _ _ _ _ g (bound_after d Reference.e2_top) gcap _ key
  rw [reload_vector] at p3
  have p4 := c4_cert d (setup_code n b d.positive h) Reference.check3 Reference.boxes3 _ le_rfl
  have p5 := c4_cert d (.c simXC) Reference.check4 Reference.boxes4 _ le_rfl
  have p6 := returnVM _ _ _ _ g (bound_after d Reference.e4_top) gcap
  exact (c3_onM (simKeyC (dims n)) (p1.seq p2) g).seq
    (p3.seq ((c3_onM _ p4 g).seq ((c3_onM _ p5 g).seq p6)))

theorem polynomial_final {b : ℕ → ℕ} (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => finalTime (b n)) := by
  have hm := ResourceScale.polynomial hb (2^160)
  have h1 := polynomial_acClock (.c seLoopKC) hm
  have h2 := polynomial_acClock c4AcP hm
  have h3 := polynomial_acClock c4AcX hm
  have h4 := polynomial_acClock (.c simXC) hm
  unfold finalTime; exp_poly

end AdvancedEncryption.ExpLUT.Asymptotic.MidCost
