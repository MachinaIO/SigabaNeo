import PE.ExpLUT.RunEncBody

/-!
# Running `enc`: `b = s B + e_b`
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m) (hH0 : H.coins 0 = pure [])

theorem idx0 (env : String → ℕ) (D : Dims) : ({ base := 0, terms := [] } : Index).eval κ env = 0 * D.N := by
  simp [Index.eval, Size.eval]

open Blocks
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000

include hH0 in
theorem preStmt : PreStmt κ m S H := by
  intro s0 s mp sx ct hshort ⟨σ, hrep, hmp, hsv, hone, hct, hlk⟩
  have hK := envE_K S κ
  refine Schoolbook.ex_columns (Q := fun s' => Inv (dims S κ) κ s0 s' mp sx (ctB (dims S κ) mp sx ct))
    (altOut_blockCols (n := BC (dims S κ)) (o := 0) (bx := .sv) (bo := .sB)
      hH0 (logUnits_good _) (fun c => (envE_ready S κ).of_bind "col" c (by decide))
      (svF (dims S κ) sx) mp hshort hrep (by simp [Size.eval, envE_BC]) (envE_N S κ) hK
      (by intro c; simp [Index.eval, Size.eval, bindVar, envE_N, Nat.mul_comm])
      (by intro c u; simp [Index.eval, Size.eval, bindVar, envE_N, envE_BC]; ring)
      (by elay) (by elay) (by simp [RB.len]) (by decide) (by decide) (by decide) (by decide)
      (by rw [hsv]) (by simp [svF]) hmp) fun _ s1 hrep1 hlk1 => ?_
  refine ex_out (out_addColumns (sz := "BC") (n := BC (dims S κ)) (b := .sB) (o := 0) hH0
      (vecMatF (dims S κ) mp 2 (BC (dims S κ)) (svF (dims S κ) sx) 0) (fun r => ct r) hrep1
      (envE_BC S κ) (envE_N S κ) hK
      (by intro c u; simp [zipIndex, Index.eval, Size.eval, bindVar, envE_N, Nat.mul_comm])
      (by simp [RB.len]) (by elay) (by decide)
      (fun r hr => by simp only [Function.update_self]; exact upd_mid hr) (fun r _ => by simp [hct])) fun s2 hrep2 hlk2 => ?_
  refine ex_nil ⟨_, hrep2, ?_, ?_, ?_, ?_, fun x hx => (hlk2 x hx).trans ((hlk1 x hx).trans (hlk x hx))⟩
  · simp [hmp]
  · simp [hsv]
  · simp [hone]
  · simp only [Function.update_self, Function.update_of_ne (show RB.ct ≠ RB.sB by decide),
      Function.update_of_ne (show RB.ct ≠ RB.x1 by decide), hct]; rfl


end AdvancedCryptography.ExpLUT.Arch.EncRun
