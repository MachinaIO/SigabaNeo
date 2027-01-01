import PE.ExpLUT.RunEncBody

/-!
# Running `enc`: `b = s B + e_b`
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m) (hH0 : H.coins 0 = pure [])

theorem idx0 (env : String → ℕ) (D : Dims) : ({ base := 0, terms := [] } : Index).eval κ env = 0 * D.N := by
  simp [Index.eval, Size.eval]

include hH0 in
theorem preStmt : PreStmt κ m S H := by
  intro s0 s mp sx ct ⟨σ, hrep, hmp, hsv, hone, hct, hlk⟩
  have hK := envE_K S κ
  refine ex_out (Q := fun s' => Inv (dims S κ) κ s0 s' mp sx (ctB (dims S κ) mp sx ct))
    (out_VecMat (mm := 2) (n := BC (dims S κ)) (b0 := .sv) (b1 := .mpk) (bo := .sB) (o0 := 0) (o1 := 0) (oo := 0) hH0
      (svF (dims S κ) sx) (fun r => mp (0 + r)) hrep
      (by simp [pvOf, Size.eval, envE_BC, envE_N, envE_K]) hK (idx0 κ _ _) (by elay)
      (idx0 κ _ _) (by elay) (idx0 κ _ _) (by elay)
      (fun r _ => by rw [hsv, Nat.zero_add]) (fun r _ => by rw [hmp])) fun s1 hrep1 hlk1 => ?_
  refine ex_out (out_RAdd (n := BC (dims S κ)) (b0 := .sB) (b1 := .ct) (bo := .ct) (o0 := 0) (o1 := 0) (oo := 0) hH0
      (vecMatF (dims S κ) mp 2 (BC (dims S κ)) (svF (dims S κ) sx) 0) (fun r => ct r) hrep1
      (by simp [pvOf, Size.eval, envE_BC, envE_N, envE_K]) hK (idx0 κ _ _) (by elay)
      (idx0 κ _ _) (by elay) (idx0 κ _ _) (by elay)
      (fun r hr => by simp only [Function.update_self]; exact upd_in _ _ hr) (fun r _ => by simp [hct])) fun s2 hrep2 hlk2 => ?_
  refine ex_nil ⟨_, hrep2, ?_, ?_, ?_, ?_, fun x hx => (hlk2 x hx).trans ((hlk1 x hx).trans (hlk x hx))⟩
  · simp [hmp]
  · simp [hsv]
  · simp [hone]
  · simp only [Function.update_self, Function.update_of_ne (show RB.ct ≠ RB.sB by decide), hct]; rfl

end AdvancedCryptography.ExpLUT.Arch.EncRun
