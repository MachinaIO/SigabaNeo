import PE.ExpLUT.RunKeyGenA7

noncomputable section

/-!
# Part A of `keyGen`: the rounds

After the `b` rounds, slot `j` of `Ar` holds `roundsPK P A b j` for every `j < W`
(`rounds_run`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo.Circuit.Run SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

theorem bv_self (e : String → ℕ) (x : String) (k : ℕ) : bindVar e x k x = k := if_pos rfl

theorem bv_ne (e : String → ℕ) {x y : String} (k : ℕ) (h : x ≠ y) : bindVar e y k x = e x := if_neg h

theorem hf_eq {D : Dims} {κ : ℕ} (mpk : MPKt D κ) {t : ℕ} (htb : t < D.b) :
    (evalPub (helperMap D) mpk).aut.Hf t = mpk.H (⟨t, htb⟩, 0) := by
  simp only [evalPub, finExt]
  rw [dif_pos (show t < (setting D).b from htb)]
  rfl

theorem aaut_eq {D : Dims} {κ : ℕ} (mpk : MPKt D κ) {t : ℕ} (htb : t < D.b) :
    (evalPub (helperMap D) mpk).aut.Aaut t = mpk.Aaut ⟨t, htb⟩ := by
  simp only [evalPub, finExt]
  rw [dif_pos (show t < (setting D).b from htb)]

/-- The rounds. -/
def roundsN : Node := .loop "t" "b" (.loop "j" (.pow2 "t") autBody)

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S : ℕ) {κ : ℕ} (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
variable {D : Dims} (mpk : MPKt D κ) (L : List ℕ)

/-- The store during the rounds: slots `j < J` of `Ar` hold `M j`. -/
def RoundsInv (env : String → ℕ) (s0 : Store) (α : ℕ → Rg D) (J : ℕ)
    (M : ℕ → Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (s : Store) : Prop :=
  Fits (explutCircuit S) κ env s ∧ Base mpk L s ∧ Fr s0 s ∧ HasR D.N D.K s "coef" (2 ^ D.b) α ∧
    (∃ g, HasR D.N D.K s "aG" (4 * D.K) g) ∧
    ∃ g, HasR D.N D.K s "Ar" (2 ^ D.b * (4 * D.K)) g ∧
      ∀ j < J, ∀ q < 4 * D.K, g (j * (4 * D.K) + q) = matF D (M j) q

include hc in
/-- **The rounds**. -/
theorem rounds_run {env : String → ℕ} (he : EnvA D κ env) {s0 s : Store}
    (hsafe : Safe (explutCircuit S) κ roundsN env) {α : ℕ → Rg D}
    (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (h0 : RoundsInv S mpk L env s0 α 1 (fun _ => A) s) :
    Good NF (RoundsInv S mpk L env s0 α (2 ^ D.b)
        (roundsPK (evalPub (helperMap D) mpk).aut A D.b))
      (Node.run (explutCircuit S) κ H roundsN env s) := by
  obtain ⟨hnt, hsafe'⟩ := hsafe
  have hl := good_loop (explutCircuit S) κ H NF (i := "t") (n := "b") (b := .loop "j" (.pow2 "t") autBody) (env := env) (s := s)
    (fun t => RoundsInv S mpk L env s0 α (2 ^ t) (roundsPK (evalPub (helperMap D) mpk).aut A t))
    ?_ ?_
  · rw [show Size.eval κ env (Size.var "b") = D.b from he.b] at hl
    exact hl
  · intro t ht s1 h1
    have htb : t < D.b := by rw [← he.b]; exact ht
    obtain ⟨hnj, hsafe''⟩ := hsafe' t ht
    have he2 := envA_bind he (Or.inr (Or.inl rfl)) t
    have hl2 := good_loop (explutCircuit S) κ H NF (i := "j") (n := .pow2 "t") (b := autBody)
      (env := bindVar env "t" t) (s := s1)
      (fun jj => RoundsInv S mpk L env s0 α (2 ^ t + jj)
        (roundsPK (evalPub (helperMap D) mpk).aut A (t + 1))) ?_ ?_
    · rw [show Size.eval κ (bindVar env "t" t) (Size.pow2 (Size.var "t")) = 2 ^ t from by
        simp only [Size.eval, bv_self]] at hl2
      rw [show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by rw [pow_succ]; ring]
      exact hl2
    · intro jj hjj s2 h2
      rw [show Size.eval κ (bindVar env "t" t) (Size.pow2 (Size.var "t")) = 2 ^ t from by
        simp only [Size.eval, bv_self]] at hjj
      obtain ⟨hs2, hb2, hfr2, hcoef2, haG2, g, hAr2, hg2⟩ := h2
      have he3 := envA_bind he2 (Or.inr (Or.inr rfl)) jj
      have hs3 : Fits (explutCircuit S) κ (bindVar (bindVar env "t" t) "j" jj) s2 :=
        (fits_bindVar _ κ jj hnj s2).mpr ((fits_bindVar _ κ t hnt s2).mpr hs2)
      refine good_mono NF ?_ (aut_step S H NF hc mpk L he3
        ((bv_ne _ jj (by decide)).trans (bv_self _ _ _)) (bv_self _ _ _) htb hjj
        (hsafe'' jj hjj) hs3 hb2 hfr2 hAr2 (roundsPK (evalPub (helperMap D) mpk).aut A t jj)
        (fun q hq => by
          rw [hg2 jj (by omega) q hq]
          simp only [roundsPK, if_pos hjj]))
      rintro s3 ⟨hs3', hb3, hfr3, hk3, hAr3⟩
      refine ⟨(fits_bindVar _ κ t hnt s3).mp ((fits_bindVar _ κ jj hnj s3).mp hs3'), hb3, hfr3,
        hasR_of_eq hcoef2 (hk3 _ (by decide)),
        haG2.imp fun g h => hasR_of_eq h (hk3 _ (by decide)), _, hAr3, fun j hj q hq => ?_⟩
      by_cases hjx : j = 2 ^ t + jj
      · subst hjx
        rw [upd_at (by nlinarith) (by nlinarith),
          show (2 ^ t + jj) * (4 * D.K) + q - (2 ^ t + jj) * (4 * D.K) = q by omega]
        simp only [roundsPK, if_neg (show ¬ 2 ^ t + jj < 2 ^ t by omega), Nat.add_sub_cancel_left,
          hf_eq mpk htb, aaut_eq mpk htb]
      · have hj' : j < 2 ^ t + jj := by omega
        rw [upd_out _ _ (Or.inl (by nlinarith)), hg2 j hj' q hq]
    · obtain ⟨hs1, hb1, hfr1, hcoef1, haG1, g, hAr1, hg1⟩ := h1
      refine ⟨hs1, hb1, hfr1, hcoef1, haG1, g, hAr1, fun j hj q hq => ?_⟩
      rw [Nat.add_zero] at hj
      rw [hg1 j hj q hq]
      simp only [roundsPK, if_pos hj]
  · obtain ⟨hs1, hb1, hfr1, hcoef1, haG1, g, hAr1, hg1⟩ := h0
    refine ⟨hs1, hb1, hfr1, hcoef1, haG1, g, hAr1, fun j hj q hq => ?_⟩
    rw [pow_zero] at hj
    rw [hg1 j hj q hq]
    obtain rfl : j = 0 := by omega
    simp only [roundsPK]

end Run

end AdvancedCryptography.ExpLUT.Arch.KGA
