import PE.ExpLUT.NandCosts.Calls
import PE.ExpLUT.RunDecBad
import PE.ExpLUT.Direct.TableWords

/-! Public size facts needed to count ExpLUT's conditional block schedules. -/

namespace AdvancedCryptography.ExpLUT.Arch.NAND
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open Direct.Compiler

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open Block

structure Sizes (k : ℕ) (e : WiringEnv) : Prop where
  positive : 0 < e "K"
  box : e "bxB" ≤ e "K"
  eta : e "eta" = 16
  width : 2 ^ e "b" = e "W"
  enc : ∀ m, m = e "Lmpk" ∨ m = e "Lx" ∨ m = 1 → m + 1 ≤ e "Ein"
  key : ∀ m, m = e "Lmsk" ∨ m = e "Lt" → m + 1 ≤ e "Kin"
  dec : ∀ m, m = e "Lsk" ∨ m = e "Lt" ∨ m = e "Lct" → m + 1 ≤ e "Din"
  eMin : 4 ≤ e "Ein"
  kMin : 3 ≤ e "Kin"
  dMin : 4 ≤ e "Din"
  eFit : e "Ein" < 2 ^ e "Wl"
  kFit : e "Kin" < 2 ^ e "Wl"
  dFit : e "Din" < 2 ^ e "Wl"
  table : (Block.table (e "S") (e "b") k (e "Lt") (e "Wl")).work =
    Cost.table (e "Lt") (e "Wl") (e "b") (e "W") (k - 1)

theorem sizes {s k : ℕ} (hs : 0 < s) (hk : 0 < k) : Sizes k (envG s k) := by
  refine ⟨positive_k s k, box_le_k s k, env_eta s k, (env_W s k).symm,
    ?_, ?_, ?_, ?_, ?_, ?_, lt_two_pow_Wl s k _ (by omega), Kin_lt s k, Din_lt s k, ?_⟩
  · intro m hm
    rw [env_Ein]
    omega
  · intro m hm
    rw [env_Kin]
    omega
  · intro m hm
    rw [env_Din]
    omega
  · rw [env_Ein]; omega
  · rw [env_Kin]; omega
  · rw [env_Din]; omega
  · have hw : (envG s k "S" * 256 - 1).log2 + 1 = envG s k "b" := by
      rw [env_b, env_S]
      exact Tables.width_eq hs
    have hl : (k - 1) * 2 ^ envG s k "b" * envG s k "b" + 2 ^ envG s k "b" ≤
        envG s k "Lt" := by
      rw [env_Lt, env_W]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) _
    have ht : envG s k "Lt" + 1 < 2 ^ envG s k "Wl" := by
      apply lt_two_pow_Wl
      rw [env_Kin]
      omega
    rw [env_W]
    exact table_work (by rwa [env_S]) hk hw hl ht

variable {k : ℕ} {e : WiringEnv}

theorem Sizes.encFields (h : Sizes k e) {j m : ℕ} (hj : 0 < j) (hj' : j < 4)
    (hm : m = e "Lmpk" ∨ m = e "Lx" ∨ m = 1) :
    (field (e "Ein") (e "Wl") 4 j m 1).work = Cost.field (e "Ein") (e "Wl") m true :=
  field_work 1 hj hj' h.eMin (h.enc m hm) h.eFit

theorem Sizes.keyFields (h : Sizes k e) {j m : ℕ} (flag : ℕ) (hj : 0 < j) (hj' : j < 3)
    (hm : m = e "Lmsk" ∨ m = e "Lt") :
    (field (e "Kin") (e "Wl") 3 j m flag).work =
      Cost.field (e "Kin") (e "Wl") m (decide (flag = 1)) :=
  field_work flag hj hj' h.kMin (h.key m hm) h.kFit

theorem Sizes.decFields (h : Sizes k e) {j m : ℕ} (flag : ℕ) (hj : 0 < j) (hj' : j < 4)
    (hm : m = e "Lsk" ∨ m = e "Lt" ∨ m = e "Lct") :
    (field (e "Din") (e "Wl") 4 j m flag).work =
      Cost.field (e "Din") (e "Wl") m (decide (flag = 1)) :=
  field_work flag hj hj' h.dMin (h.dec m hm) h.dFit

end AdvancedCryptography.ExpLUT.Arch.NAND
