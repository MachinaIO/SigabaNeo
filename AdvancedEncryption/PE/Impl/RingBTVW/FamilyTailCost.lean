import PE.Impl.RingBTVW.FamilySetupCost
import PE.Impl.RingBTVW.Prog.SetupL

/-! Polynomial costs for the encoded secrets drawn by the hybrid setup programs. -/

namespace AdvancedEncryption.RingBTVW.Family

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Encode
open AdvancedEncryption.RingBTVW.Prog

private structure PolyBnd (B : ℕ → Bnd) : Prop where
  threshold : PolynomiallyBounded (fun n => (B n).S₀)
  width : PolynomiallyBounded (fun n => (B n).a)
  scratch : PolynomiallyBounded (fun n => (B n).s)
  time {x y : ℕ → ℕ} : PolynomiallyBounded x → PolynomiallyBounded y →
    PolynomiallyBounded (fun n => (B n).T (x n) (y n))

private theorem PolyBnd.seq {A B} (a : PolyBnd A) (b : PolyBnd B) :
    PolyBnd (fun n => (A n).seq (B n)) where
  threshold := a.threshold.max b.threshold
  width := a.width.add b.width
  scratch := a.scratch.add b.scratch
  time hx hy := (a.time hx hy).add (b.time (hx.add a.width) (hy.add a.scratch))

private theorem PolyBnd.count {A k} (a : PolyBnd A) (hk : PolynomiallyBounded k) :
    PolyBnd (fun n => (A n).count (k n)) where
  threshold := a.threshold.max hk
  width := hk.mul a.width
  scratch := hk.mul a.scratch
  time {x y} hx hy := by
    have hw := a.width
    have hs := a.scratch
    have hb := a.time (hx.add (hk.mul hw)) (hy.add (hk.mul hs))
    simp only [Bnd.count, countT]
    fun_prop

private theorem PolyBnd.prim (w s : ℕ) : PolyBnd (fun _ => Bnd.prim w s) where
  threshold := .const _
  width := .const _
  scratch := .const _
  time hx hy := by simp only [Bnd.prim, tBit]; fun_prop

private theorem polyCoin : PolyBnd (fun _ => bCoin) where
  threshold := .const _
  width := .const _
  scratch := .const _
  time hx hy := by simp only [bCoin, tCoin]; fun_prop

private theorem polySampler : PolyBnd (fun n => (sampler n).B) where
  threshold := modulusBits_polynomial.mono_of_le sampler_threshold
  width := by simp only [sampler_width]; exact modulusBits_polynomial
  scratch := by simp only [sampler_scratch]; exact .const _
  time {x y} hx hy := by
    apply PolynomiallyBounded.mono_of_le _ (fun n => sampler_linear n (x n) (y n))
    unfold samplerFactor
    fun_prop

private theorem columns_eq_config (n : ℕ) : (config n).d = columns n := rfl
private theorem flood_eq_config (n : ℕ) : (config n).w = floodBits n := rfl

local macro "param_poly" : tactic => `(tactic| (
  try simp only [nW_eq, nR_eq, nE_eq, nPsi_eq, nC0_eq, nC1_eq, nCj_eq, lenFin, len_col, len_trap]
  try simp only [columns_eq_config, flood_eq_config]
  fun_prop))

local macro "tail_poly" : tactic => `(tactic| (
  simp only [bTail3, bTailI, bRest, bEncCoins, bCt, bCoins, bZeros, bEntB, bEntF]
  with_reducible (repeat' first | apply PolyBnd.seq | apply PolyBnd.count | exact polyCoin | apply PolyBnd.prim | exact polySampler)
  all_goals param_poly))

private theorem polyTail3 : PolyBnd (fun n => bTail3 (digit_capacity n) (config n) (sampler n).B) := by
  tail_poly

private theorem polyTailI : PolyBnd (fun n => bTailI (digit_capacity n) (config n) (sampler n).B) := by
  tail_poly

private noncomputable def tailFive (n : ℕ) : Bnd :=
  let d := degree n
  let k := modulusBits n
  let h := digit_capacity n
  let c := config n
  ⟨s5 h c, d*k + (nW h c + (nR h c * (1+(d*k-1)) + nE (N := d) h * (min c.w k + (k-c.w)))),
   0 + (0 + (nR h c * (0+0) + nE (N := d) h * (0+0))), tTail5 h c, by
     intro x x' y y' hx hy
     simp only [tTail5, tCoins, tZeros, tEntB, tEntF, countT, tCoin, tBit]
     gcongr⟩

private theorem polyTail5 : PolyBnd tailFive where
  threshold := by simp only [tailFive, s5]; param_poly
  width := by simp only [tailFive]; param_poly
  scratch := by simp only [tailFive]; param_poly
  time {x y} hx hy := by
    apply PolynomiallyBounded.mono_of_le _
      (fun n => lin_tTail5 (digit_capacity n) (config n) (x n) (y n))
    simp only [wTail5, eTail5]
    param_poly

private theorem append_resources {B : ℕ → Bnd} {p : ℕ → XProg 7}
    (pb : PolyBnd B) (laws : ∀ n, ATBb (p n) (B n)) {x y : ℕ → ℕ}
    (hx : PolynomiallyBounded x) (hy : PolynomiallyBounded y) :
    let program := fun n => dropHead (seq (appendTapeP 0 1 3 4) (p n))
    PolynomiallyBounded (fun n => timeBoundT (program n) (io2 (R := 5) (x n) (y n) 0)) ∧
    PolynomiallyBounded (fun n => lenBoundT (program n) (io2 (R := 5) (x n) (y n) 0) 0) := by
  let M := fun n => x n + y n + (B n).a + (max (y n) (B n).S₀ + (B n).s)
  let bound := fun n => max (y n) (B n).S₀
  have hM : PolynomiallyBounded M := ((hx.add hy).add pb.width).add ((hy.max pb.threshold).add pb.scratch)
  have hs : PolynomiallyBounded bound := hy.max pb.threshold
  have hm (n : ℕ) (i : Fin 7) : lenBoundT (seq (appendTapeP 0 1 3 4) (p n)) (io2 (R := 5) (x n) (y n) 0) i ≤ M n := by
    apply (len_appendTail (laws n) (x n) (y n) i).trans
    simp only [M, shp]; split_ifs <;> omega
  constructor
  · refine PolynomiallyBounded.mono_of_le (g := fun n =>
        (2*(x n+y n+1)+3) + (tApp (x n) (bound n) (y n) +
          (B n).T (x n+y n) (bound n) + 6*(2*(M n+1)+3))) ?_ (fun n =>
      (time_dropHead _ _ _ _ (hm n)).trans <| Nat.add_le_add_left
        (Nat.add_le_add_right (time_appendTail (laws n) _ _) _) _)
    have ht := pb.time (hx.add hy) hs
    simp only [tApp, tBit]; fun_prop
  · exact hM.mono_of_le fun n => (len_dropHead _ _ _ _ (hm n 0) 0)

theorem setup3_resources {x y : ℕ → ℕ} (hx : PolynomiallyBounded x) (hy : PolynomiallyBounded y) :
    PolynomiallyBounded (fun n => timeBoundT (dropHead (setup3P (digit_capacity n) (config n) (sampler n).P)) (io2 (R := 5) (x n) (y n) 0)) ∧
    PolynomiallyBounded (fun n => lenBoundT (dropHead (setup3P (digit_capacity n) (config n) (sampler n).P)) (io2 (R := 5) (x n) (y n) 0) 0) :=
  append_resources polyTail3 (fun n => atbb_tail3P _ _ _ (sampler n).atb (sampler n).pres6) hx hy

theorem setup5_resources {x y : ℕ → ℕ} (hx : PolynomiallyBounded x) (hy : PolynomiallyBounded y) :
    PolynomiallyBounded (fun n => timeBoundT (dropHead (setup5P (digit_capacity n) (config n))) (io2 (R := 5) (x n) (y n) 0)) ∧
    PolynomiallyBounded (fun n => lenBoundT (dropHead (setup5P (digit_capacity n) (config n))) (io2 (R := 5) (x n) (y n) 0) 0) :=
  append_resources polyTail5 (fun n => atb_tail5P (digit_capacity n) (config n)) hx hy

theorem setupI_resources {x y : ℕ → ℕ} (hx : PolynomiallyBounded x) (hy : PolynomiallyBounded y) :
    PolynomiallyBounded (fun n => timeBoundT (dropHead (setupIP (digit_capacity n) (config n) (sampler n).P)) (io2 (R := 5) (x n) (y n) 0)) ∧
    PolynomiallyBounded (fun n => lenBoundT (dropHead (setupIP (digit_capacity n) (config n) (sampler n).P)) (io2 (R := 5) (x n) (y n) 0) 0) :=
  append_resources polyTailI (fun n => atbb_tailIP _ _ _ (sampler n).atb (sampler n).pres6) hx hy

@[fun_prop] private theorem size_count_word {k : ℕ} (t c : Fin k) {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) : PolynomiallyBounded (fun n => (natP t c (f n)).size) :=
  PolynomiallyBounded.mono_of_le (g := fun n => 195 * f n + 36) (by fun_prop)
    (fun n => size_natP_le t c _ _ Nat.lt_two_pow_self)

local macro "setup_states" : tactic => `(tactic| (
  simp only [dropHead, setup3P, setupIP, setup5P, tail3P, tailIP, tail5P, restP, encCoinsP, ctP,
    repF, entB, entF, coinsF, zerosF, withCount, forN, size_seq, size_loop]
  param_poly))

theorem setup3_states (hs : PolynomiallyBounded (fun n => (sampler n).P.size)) :
    PolynomiallyBounded (fun n => (dropHead (setup3P (digit_capacity n) (config n) (sampler n).P)).size) := by
  setup_states

theorem setupI_states (hs : PolynomiallyBounded (fun n => (sampler n).P.size)) :
    PolynomiallyBounded (fun n => (dropHead (setupIP (digit_capacity n) (config n) (sampler n).P)).size) := by
  setup_states

theorem setup5_states :
    PolynomiallyBounded (fun n => (dropHead (setup5P (digit_capacity n) (config n))).size) := by
  setup_states

end AdvancedEncryption.RingBTVW.Family
