import PE.ExpLUT.Impl.TableCorrect
import PE.ExpLUT.Impl.TableTimeMain
import PE.ExpLUT.Impl.TableObl

/-!
# Time facts shared by all parameters (`TableParse` machine)
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words SigabaNeo.ComponentMachines.TableLoops
open scoped Prog

namespace TableTM

theorem canon_eq (S b T M Wl : ℕ) :
    canon TableParse 48 [S, b, T, M, Wl] = ofList (I0 S b T M Wl (List.replicate M false) 0) := by
  rw [canon, show TableParse.zeroInputs [S, b, T, M, Wl] = [List.replicate M 0, [0]] by
    simp [Component.zeroInputs, TableParse, pt, Component.env, Size.eval, List.lookup], inputStore_eq]
  congr 3
  induction M with
  | zero => rfl
  | succ M ih => rw [List.replicate_succ, List.flatMap_cons, ih]; rfl

theorem f1_outp : F1 outp := rfl

theorem time_outp (s : Tape.Store 48) (B : ℕ) (hB : 1 ≤ B) (hs : maxLen s ≤ B) :
    exactTime outp s ≤ 200 * B + 200 := by
  have h1 := exactTime_le_cnt outp s (maxLe_of_f1 hB outp f1_outp s hs)
  have h2 := cnt_le_cntU B outp rfl s
  have h3 : cntU B outp ≤ 200 * B + 200 := by
    simp only [outp, seqs, cntU, cp, clr, Prim.pad]
    ring_nf
    omega
  omega

/-- The lower bound from the input words. -/
theorem time_ge_inputs (S b T M Wl : ℕ) :
    M + Wl + Nat.size S + Nat.size b + 1 ≤ 3 * exactTime prog (canon TableParse 48 [S, b, T, M, Wl]) := by
  have g0 := maxLen_le_exactTime prog charges (canon TableParse 48 [S, b, T, M, Wl])
  rw [canon_eq] at g0 ⊢
  set X := maxLen (ofList (I0 S b T M Wl (List.replicate M false) 0) : Tape.Store 48) with hX
  have m5 := le_maxLen_ofList (k := 48) (I0 S b T M Wl (List.replicate M false) 0) 5
  have m6 := le_maxLen_ofList (k := 48) (I0 S b T M Wl (List.replicate M false) 0) 6
  have m0 := le_maxLen_ofList (k := 48) (I0 S b T M Wl (List.replicate M false) 0) 0
  have m1 := le_maxLen_ofList (k := 48) (I0 S b T M Wl (List.replicate M false) 0) 1
  rw [← hX] at m5 m6 m0 m1
  simp only [I0, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ,
    List.getD_cons_zero, List.length_replicate, Component.length_bitsBE] at m5 m6 m0 m1
  omega

/-! ### The cost -/

/-- `A = ⌈log₂ (256 S)⌉`. -/
def costA : Size := .clog2 (.mul "S" 256)

/-- `T (2^A (A + 1) + 2^b (A + b + 1) + 1)`. -/
def costR : Size :=
  .mul "T" (.add (.add (.mul (.pow2 costA) (.add costA 1))
    (.mul (.pow2 "b") (.add (.add costA "b") 1))) 1)

/-- `M + Wl + T + T 2^b b + 2^A A + 2^b + ⌈log₂ S⌉ + ⌈log₂ b⌉ + 1`. -/
def costB : Size :=
  .add (.add (.add (.add (.add (.add (.add (.add "M" "Wl") "T") (.mul (.mul "T" (.pow2 "b")) "b"))
    (.mul (.pow2 costA) costA)) (.pow2 "b")) (.clog2 "S")) (.clog2 "b")) 1

/-- The cost: `costR · costB + (M + Wl + ⌈log₂ S⌉ + ⌈log₂ b⌉ + 1)`. -/
def cost : Size :=
  .add (.mul costR costB) (.add (.add (.add (.add "M" "Wl") (.clog2 "S")) (.clog2 "b")) 1)

/-- The word bound with `⌈log₂⌉` for the sizes. -/
def BmC (S b T M Wl : ℕ) : ℕ :=
  M + Wl + T + T * 2 ^ b * b + 2 ^ aw S * aw S + 2 ^ b + Nat.clog 2 S + Nat.clog 2 b + 1

theorem cost_eval (S b T M Wl : ℕ) :
    cost.eval 0 (TableParse.env [S, b, T, M, Wl]) =
      Rm S b T * BmC S b T M Wl + (M + Wl + Nat.clog 2 S + Nat.clog 2 b + 1) := rfl

theorem bmC_le (S b T M Wl : ℕ) : BmC S b T M Wl ≤ Bm S b T M Wl := by
  have := clog_le_size S; have := clog_le_size b
  simp only [BmC, Bm]; omega

theorem bm_le (S b T M Wl : ℕ) : Bm S b T M Wl ≤ BmC S b T M Wl + 2 := by
  have := size_le_clog S; have := size_le_clog b
  simp only [BmC, Bm]; omega

/-! ### `T = 0` -/

theorem maxLen_canon_le (S b T M Wl : ℕ) :
    maxLen (ofList (I0 S b T M Wl (List.replicate M false) 0) : Tape.Store 48) ≤
      M + Wl + Nat.size S + Nat.size b + Nat.size T := by
  have := size_le_self M; have := size_le_self Wl
  refine maxLen_ofList_le ?_
  simp only [I0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Component.length_bitsBE, List.length_replicate]
  omega

theorem time_T0 (S b M Wl : ℕ) :
    exactTime prog (canon TableParse 48 [S, b, 0, M, Wl]) ≤
      500 * (M + Wl + Nat.size S + Nat.size b + 1) := by
  rw [canon_eq]
  set s : Tape.Store 48 := ofList (I0 S b 0 M Wl (List.replicate M false) 0) with hs
  have hm := maxLen_canon_le S b 0 M Wl
  rw [← hs, Nat.size_zero, Nat.add_zero] at hm
  have h2 : s 2 = [] := by simp [hs, I0, Component.bitsBE]
  have hb : exactTime body s = 1 + (2 * (maxLen s + 1) + 3) := by
    rw [body, exactTime_ifBlank, if_pos h2]; rfl
  have hr : run body s = Function.update s 32 (false :: s 32) := by
    rw [body, run_ifBlank, if_pos h2]; rfl
  have h32 : s 32 = [] := by simp [hs, I0]
  have hml : maxLen (run body s) ≤ maxLen s + 1 := by
    rw [hr]; exact maxLen_update_le _ _ _ (by omega) (by simp [h32])
  have ho := time_outp (run body s) (maxLen s + 1) (by omega) hml
  rw [prog, exactTime_seq, hb]
  omega

/-! ### `S > 0`, `T > 0` -/

theorem time_main {S T : ℕ} (hS : 0 < S) (hT : 0 < T) (b M Wl : ℕ) {Kp : ℕ}
    (hpre : exactTime pre (ofList (I0 S b T M Wl (List.replicate M false) 0)) ≤
      Kp * (Rm S b T * Bm S b T M Wl)) :
    exactTime prog (canon TableParse 48 [S, b, T, M, Wl]) ≤
        (Kp + 2000) * (Rm S b T * Bm S b T M Wl) ∧
      Rm S b T * Bm S b T M Wl ≤ 10 * exactTime prog (canon TableParse 48 [S, b, T, M, Wl]) := by
  rw [canon_eq]
  have hW : (List.replicate M false).length = M := List.length_replicate
  have e1 := exactTime_body_main hS hT b M Wl (List.replicate M false) 0
  have e2 := run_body_main hS hT b M Wl (List.replicate M false) 0
  have u1 := time_mainRest_le (b := b) (Wl := Wl) (l := 0) hS hT hW
  have l1 := time_mainRest_ge (b := b) (Wl := Wl) (l := 0) hS hT hW
  have m1 := maxLen_mainRest (b := b) (T := T) (Wl := Wl) (l := 0) hS hW
  have hb := bm_pos (S := S) (b := b) (T := T) (M := M) (Wl := Wl)
  have hR : 1 ≤ Rm S b T := by
    unfold Rm; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have ho := time_outp (run body (ofList (I0 S b T M Wl (List.replicate M false) 0)))
    (3 * Bm S b T M Wl) (by omega) (by rw [e2]; exact m1)
  have hRB : Bm S b T M Wl ≤ Rm S b T * Bm S b T M Wl := Nat.le_mul_of_pos_left _ hR
  rw [prog, exactTime_seq, e1]
  constructor
  · nlinarith
  · omega

end TableTM

end AdvancedCryptography.ExpLUT.Arch
