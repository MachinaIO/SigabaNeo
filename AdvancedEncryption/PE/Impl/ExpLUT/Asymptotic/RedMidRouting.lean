import PE.Impl.ExpLUT.Asymptotic.RedMidPrepare
import PE.Impl.ExpLUT.Asymptotic.RedMidViews
import PE.Impl.ExpLUT.Prog.RedKeyStorage

/-! The 105 physical register-machine tapes inside the 247-tape simulated key handler. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.MidCost
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.RedKeyM
open AdvancedEncryption.ExpLUT.Prog.RedKeyMid AdvancedEncryption.ExpLUT.Prog.RedKeyC
open AdvancedEncryption.ExpLUT.Prog.KeyTime
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

def entryTime (M : ℕ) := (105*(M+1)+3)*(2*M+5)

theorem enterVM (cfg : ReductionConfig) (M : ℕ) (a : Fin 105 → ℕ) (g : Fin 247 → ℕ)
    (top : ∀ t, a t ≤ M) (hr : cfg.D.N*cfg.D.K ≤ M) (hn : cfg.D.N ≤ M) (hk : cfg.D.K ≤ M)
    (b : Fin 64 → ℕ) (hb0 : a 0 ≤ b 0) (hb1 : a 1 ≤ b 1) :
    Cert (@midEnter cfg) (c3S a g) (c3S (layout M cfg.D.N cfg.D.K b) g) (entryTime M) := by
  let D := cfg.D
  have p := cert_vmPre M D.N D.K a top hn hk hr
  have hi := preResult_inputs M D.N D.K a top hn hk hr
  have e : preResult D.N D.K a ≤ layout M D.N D.K b := by
    apply le_layout M _ _ b _ hi.top hi.templateK hi.templateN hi.zeros.le hi.ones
    intro r
    by_cases h0 : r = 0
    · subst h0; simpa [preResult,tR] using hb0
    by_cases h1 : r = 1
    · subst h1; simpa [preResult,tR] using hb1
    have n0 : tR r ≠ 41 := fun he => h0 (tR_inj (he.trans rfl))
    have n1 : tR r ≠ 42 := fun he => h1 (tR_inj (he.trans rfl))
    simp only [preResult, n0, n1, ite_false, blankVM]
    rw [show MVM.enc D.N D.K (fun _ => []) (tR r) = [] from MVM.encX_tR r]
    exact Nat.zero_le _
  have hf := Cert.frame rkE (a := c3S a g) (b := layout M D.N D.K b) (p := .prog (MVM.IO.pre D.N D.K (fun _ => 0)))
    (by rw [show c3S a g ∘ rkE = a from c3S_restrict ..]; exact p.mono le_rfl e le_rfl)
  rw [c3_embedF] at hf
  exact hf

private theorem below_out (a b M : ℕ) (ha : a ≤ M) (hb : b ≤ M) : ∀ t, out a b M t ≤ M := by
  intro t; unfold out; split_ifs <;> omega

theorem zeroStorage (a b M : ℕ) : out a b M = c3S (fun _ => 0) (out a b M) := by
  funext t
  by_cases hl : t.val < 105
  · have e : t = rkE ⟨t.val,hl⟩ := Fin.ext rfl
    rw [e,c3S_lo]; unfold out
    split_ifs <;> first | rfl | (rename_i hz; have := congrArg Fin.val hz; simp [rkE_val,tCt,tMpk,tSig,tC] at this; omega)
  · exact (c3S_hi _ _ _ (by omega)).symm

def prepareRegs (x c : ℕ) := Function.update (Function.update (Function.update (fun _ : Fin 64 => 0) 2 x) rCs c) rB1 1

theorem loadPrepare (D : Dims) (M : ℕ) (g : Fin 247 → ℕ) (hg : ∀ t, g t ≤ M)
    (hN : D.N ≤ M) (hK : D.K ≤ M) (hNK : D.N*D.K ≤ M) :
    Cert (.prog midLdM2) (c3S (layout M D.N D.K (fun _ => 0)) g)
      (c3S (layout M D.N D.K (prepareRegs (g tMpk) (g tC))) g) (3*(2*(M+3)+5)) := by
  refine ⟨?_, (c1CX_bounds midLdM2 (by simp [midLdM2,c1CX]) _ _
    (c3S_top (layout_top M D.N D.K _ (fun _ => by omega) hNK hN hK) hg)).2⟩
  change Tape.Prog.lenBoundT midLdM2 _ ≤ _
  simp only [midLdM2,Tape.Prog.lenBoundT]
  rw [c3_ld _ _ _ _ (by decide), c3_ld _ _ _ _ (by decide), c3_cons]
  simp only [← layout_update,layout_register,Function.update_of_ne (by decide : rB1 ≠ rCs),
    Function.update_of_ne (by decide : rB1 ≠ 2)]
  exact le_rfl

def loadedRegs (g : Fin 247 → ℕ) := Function.update (Function.update (Function.update
  (Function.update (fun _ : Fin 64 => 0) 0 (g tSig)) 1 (g tCt)) 2 (g tMpk)) rCs (g tC)

theorem loadPacket (D : Dims) (M : ℕ) (g : Fin 247 → ℕ) (hg : ∀ t, g t ≤ M)
    (hN : D.N ≤ M) (hK : D.K ≤ M) (hNK : D.N*D.K ≤ M) :
    let b := Function.update (Function.update (fun _ : Fin 64 => 0) 0 M) 1 M
    Cert (.prog midLdPk) (c3S (layout M D.N D.K b) g)
      (c3S (layout M D.N D.K (loadedRegs g)) g) (4*(2*(M+4)+5)) := by
  dsimp only
  have ht : ∀ r, Function.update (Function.update (fun _ : Fin 64 => 0) 0 M) 1 M r ≤ M := by
    intro r; simp only [Function.update_apply]; split_ifs <;> omega
  refine ⟨?_,(c1CX_bounds midLdPk (by simp [midLdPk,c1CX]) _ _ (c3S_top (layout_top M _ _ _ ht hNK hN hK) hg)).2⟩
  change Tape.Prog.lenBoundT midLdPk _ ≤ _
  simp only [midLdPk,Tape.Prog.lenBoundT]
  rw [c3_ld _ _ _ _ (by decide), c3_ld _ _ _ _ (by decide), c3_ld _ _ _ _ (by decide), c3_ld _ _ _ _ (by decide)]
  simp only [← layout_update]
  apply c3S_mono _ le_rfl
  apply layout_mono
  intro r
  simp only [loadedRegs,Function.update_apply]; split_ifs <;> simp_all


noncomputable def saved (n a b : ℕ) :=
  let S := capacity (dims n) a b
  Function.update (out a b S) tAF (KeyEval.budget (dims n) S)

noncomputable def headTime (n a b : ℕ) :=
  let D := dims n
  let S := capacity D a b
  let M := KeyEval.budget D S
  clock D S+(entryTime M+(3*(2*(M+3)+5)+(prepareTime M D.N D.K+
    (1*(2*(M+1)+5)+(entryTime M+4*(2*(M+4)+5))))))

theorem head (n a b : ℕ) {q : XProg 247} {z : Fin 247 → ℕ} {t : ℕ}
    (tail : let D := dims n
            let M := KeyEval.budget D (capacity D a b)
            Cert q (c3S (layout M D.N D.K (loadedRegs (saved n a b))) (saved n a b)) z t) :
    let cfg := reductionConfig n
    Cert (.seq (@m1P cfg) <| .seq (@midEnter cfg) <| .seq (.prog midLdM2) <|
      .seq (onM (@m2C cfg)) <| .seq (.prog midStA) <| .seq (@midEnter cfg) <| .seq (.prog midLdPk) q)
      (io2 a b 0) z (headTime n a b+t) := by
  let D := dims n
  let S := capacity D a b
  let M := KeyEval.budget D S
  let g := out a b S
  let g' := saved n a b
  let cfg := reductionConfig n
  have leS : S ≤ M := (KeyEval.budget_bounds D S).1
  have ha : a ≤ S := by dsimp only [S,capacity,templateCap]; omega
  have hb : b ≤ S := by dsimp only [S,capacity,templateCap]; omega
  have hs : ∀ i, g i ≤ M := fun i => (below_out _ _ _ ha hb i).trans leS
  have hs' : ∀ i, g' i ≤ M := fun i => by
    simp only [g',saved,Function.update_apply]; split_ifs <;> first | exact le_rfl | exact hs i
  have cap := KeyEval.budget_capacity n S
  have h1 : 1 ≤ M := (show 1 ≤ (2:ℕ)^22 by decide).trans cap.table
  have hgmpk : g tMpk = S := by simp [g,out,tMpk,tCt]
  let br := prepareRegs (g tMpk) (g tC)
  have hbr : ∀ r, br r ≤ M := fun r => by
    simp only [br,prepareRegs,Function.update_apply]; split_ifs <;> first | exact hs _ | omega
  have hr := layout_inputs M D.N D.K br hbr cap.ring cap.degree cap.width
  have p1 : Cert (@m1P cfg) (io2 a b 0) (c3S (fun _ => 0) g) (clock D S) := by
    rw [←zeroStorage]; exact views n a b
  have p2 := enterVM cfg M (fun _ => 0) g (fun _ => Nat.zero_le _) cap.ring cap.degree cap.width
    (fun _ => 0) le_rfl le_rfl
  have p3 := loadPrepare D M g hs cap.degree cap.width cap.ring
  have p4 := c3_onM _ (prepareProgram n S br hr (by simp [br,prepareRegs])
    (by simp [br,prepareRegs,hgmpk])) g
  let machine := layout M D.N D.K (fun _ => M)
  have htop : ∀ i, machine i ≤ M := layout_top M _ _ _ (fun _ => le_rfl) cap.ring cap.degree cap.width
  have p5 : Cert (.prog midStA) (c3S machine g) (c3S machine g') (1*(2*(M+1)+5)) := by
    refine ⟨?_,(c1CX_bounds midStA (by simp [midStA,c1CX]) _ _ (c3S_top htop hs)).2⟩
    change Prim.lenT (.copy tAF (tRg 8)) _ ≤ _
    rw [c3_st _ _ _ _ (by decide)]
    simp only [machine,layout_register]
    exact le_rfl
  have p6 := enterVM cfg M machine g' htop cap.ring cap.degree cap.width
    (Function.update (Function.update (fun _ : Fin 64 => 0) 0 M) 1 M)
    (by simpa using htop 0) (by simpa using htop 1)
  have p7 := loadPacket D M g' hs' cap.degree cap.width cap.ring
  apply (p1.seq (p2.seq (p3.seq (p4.seq (p5.seq (p6.seq (p7.seq tail))))))).mono le_rfl le_rfl
  dsimp only [headTime,M,S,D]; omega

theorem polynomial_head {a b : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => headTime n (a n) (b n)) := by
  have hs := polynomial_capacity ha hb
  have hc := polynomial_clock ha hb
  have hm := KeyEval.polynomial_budget hs
  have hp := polynomial_prepare hs
  simp only [headTime,entryTime]
  exp_poly

end AdvancedEncryption.ExpLUT.Asymptotic.MidCost
