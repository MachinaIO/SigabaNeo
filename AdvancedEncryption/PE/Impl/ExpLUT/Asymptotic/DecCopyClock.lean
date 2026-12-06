import PE.Impl.ExpLUT.Asymptotic.DecRegisterDegree

/-! Time of a compiled loop with the counter length installed by its preceding copy. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.DecDegree
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.RingVM
private def copied (g : Fin 200 → ℕ) : Code → Fin 200 → ℕ
  | .cp d s => Function.update g d (g s)
  | _ => g

private def follow (loop : ℕ → ℕ → ℕ) (seq branch : ℕ → ℕ → ℕ) (leaf : Code → ℕ)
    (g : Fin 200 → ℕ) : Code → (Fin 200 → ℕ) → ℕ
  | .seq p q, cur => seq (follow loop seq branch leaf g p cur) (follow loop seq branch leaf g q (copied g p))
  | .ifb _ p q, cur => branch (follow loop seq branch leaf g p cur) (follow loop seq branch leaf g q cur)
  | .rep t p, cur => loop (cur t) (follow loop seq branch leaf g p g)
  | c, _ => leaf c

noncomputable def copyClock (M N K : ℕ) (B : Fin 200 → ℕ) :=
  follow (fun r t => r*(2*supB (encB M N K B)+3+t+1)+2) (·+·)
    (fun p q => max p q + 1) (instrTime M N K B) B

def copyDegree (g : Fin 200 → ℕ) := follow (fun r t => r + max 6 t) max max (clockGrade g) g

theorem copyClock_sound (M N K : ℕ) (B : Fin 200 → ℕ) (hNK : N*K ≤ M) (hK : K ≤ M) (hN : N ≤ M)
    (c : Code) (hc : Closed M N K B c) (cur : Fin 200 → ℕ) (l : Fin 247 → ℕ)
    (hl : l ≤ encB M N K B) (hh : ∀ i, l (tWd i) ≤ cur i) :
    (compile c).timeBoundT l ≤ copyClock M N K B c cur := by
  have lens (p) (hp : Closed M N K B p) {l' : Fin 247 → ℕ} (h : l' ≤ encB M N K B) :=
    ((XProg.lenBoundT_mono (compile p)) h).trans (compile_time M N K B hNK hK hN p hp).2
  have reg {l' : Fin 247 → ℕ} (h : l' ≤ encB M N K B) (i : Fin 200) : l' (tWd i) ≤ B i := by
    simpa only [encB_tWd] using h (tWd i)
  have afterCopy (p) (hp : Closed M N K B p) {l' : Fin 247 → ℕ} (h : l' ≤ encB M N K B)
      (i : Fin 200) : (compile p).lenBoundT l' (tWd i) ≤ copied B p i := by
    cases p with
    | cp d s =>
      simpa only [copied,encB_tWd] using ((Flow.codeOK_cp M N K B d s l' h).2 (tWd i))
    | _ => exact reg (lens _ hp h) i
  induction c generalizing l cur with
  | seq p q ih jh =>
    exact Nat.add_le_add (ih hc.1 cur l hl hh) (jh hc.2 _ _ (lens p hc.1 hl) (afterCopy p hc.1 hl))
  | ifb t p q ih jh =>
    exact Nat.add_le_add_right (max_le_max (ih hc.1 cur l hl hh) (jh hc.2 cur l hl hh)) 1
  | rep t p ih =>
    have l0 := tailB_le (tWd t) (encB M N K B)
    have inv : XProg.loopStepT (tWd t) (compile p) (encB M N K B) ≤ encB M N K B := lens p hc l0
    apply (XProg.timeBoundT_loop_le_of_inv _ _ hl inv).trans
    exact Nat.add_le_add_right (Nat.mul_le_mul (hh t) (Nat.add_le_add_right
      (Nat.add_le_add_left (ih hc B _ l0 (reg l0)) _) 1)) 2
  | _ => exact ((XProg.timeBoundT_mono _) hl).trans (compile_time M N K B hNK hK hN _ hc).1


theorem copyClock_degree {M N K : ℕ → ℕ} {R : ℕ → Fin 200 → ℕ} {g : Fin 200 → ℕ}
    (hm : PolyCost M 6) (hn : PolyCost N 2) (hk : PolyCost K 1)
    (hr : ∀ i, PolyCost (fun n => R n i) (g i)) (hg : ∀ i, g i ≤ 6)
    (hs : PolyCost (fun n => supB (encB (M n) (N n) (K n) (R n))) 6)
    (c : Code) (v : ℕ → Fin 200 → ℕ) (u : Fin 200 → ℕ)
    (hu : ∀ i, PolyCost (fun n => v n i) (u i)) :
    PolyCost (fun n => copyClock (M n) (N n) (K n) (R n) c (v n)) (copyDegree g c u) := by
  have hcopy (p : Code) (i : Fin 200) :
      PolyCost (fun n => copied (R n) p i) (copied g p i) := by
    cases p with
    | cp d s =>
      by_cases h : i = d
      · subst i; simpa only [copied,Function.update_self] using hr s
      · simpa only [copied,Function.update_of_ne h] using hr i
    | _ => exact hr i
  induction c generalizing v u with
  | seq p q ih jh => exact (ih v u hu).add (jh _ _ (hcopy p))
  | ifb t p q ih jh =>
    simpa only [copyDegree,copyClock,follow,Nat.max_zero] using ((ih v u hu).max (jh v u hu)).add (.const 1)
  | rep t p ih =>
    have body := ih R g hr
    have overhead := ((PolyCost.const 2).mul hs).add (.const 3)
    simpa only [copyDegree,copyClock,follow,Nat.zero_add,Nat.max_zero] using
      ((hu t).mul ((overhead.add body).add (.const 1))).add (.const 2)
  | _ => simp only [copyClock,copyDegree,follow]; apply instruction_degree hm hn hk hr hg

end AdvancedEncryption.ExpLUT.Asymptotic.DecDegree
