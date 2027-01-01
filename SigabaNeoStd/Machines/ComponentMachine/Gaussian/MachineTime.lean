import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Machine

/-!
# The running time of the Gaussian sampler machine

`tight_gauss`: the exact time of the machine is `Θ((n N (tapeBits X + K))²)`.
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler SigabaNeo.Lattices.Trapdoor.MP12

variable {n N K X : ℕ}

/-! ### Sizes -/

theorem tapeBits_facts (X : ℕ) : X ≤ Dyadic.tapeBits X ∧ 8 * (X * X) ≤ Dyadic.tapeBits X ∧
    Dyadic.testBits X ≤ Dyadic.tapeBits X ∧ X * Dyadic.testBits X ≤ Dyadic.tapeBits X ∧
    Dyadic.attemptBits X ≤ Dyadic.tapeBits X + 1 := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp [Dyadic.tapeBits, Dyadic.testBits, Dyadic.attemptBits, Dyadic.magnitudeBits]
  · have hab : Dyadic.attemptBits X =
        1 + Dyadic.magnitudeBits X + X * Dyadic.testBits X := rfl
    have hY : Dyadic.tapeBits X = 8 * X * X * Dyadic.attemptBits X := rfl
    have h8 : 8 * X * X = 8 * (X * X) := by ring
    have hxx : X ≤ X * X := Nat.le_mul_self X
    have h1 : 1 ≤ 8 * X * X := by omega
    have hA : Dyadic.attemptBits X ≤ 8 * X * X * Dyadic.attemptBits X :=
      Nat.le_mul_of_pos_left _ h1
    have hB : 8 * X * X ≤ 8 * X * X * Dyadic.attemptBits X :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hC : Dyadic.testBits X ≤ X * Dyadic.testBits X := Nat.le_mul_of_pos_left _ hX
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Every word of the machine is at most `24 n N (tapeBits X + K)` long. -/
theorem LG_le (hn : n ≠ 0) (hN : N ≠ 0) (h1 : 1 ≤ Dyadic.tapeBits X + K) :
    LG n N K X ≤ 24 * (n * N * (Dyadic.tapeBits X + K)) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := tapeBits_facts X
  have n1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have N1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hnN : 1 ≤ n * N := Nat.mul_le_mul n1 N1
  have a1 : n ≤ n * N := Nat.le_mul_of_pos_right _ N1
  have a2 : N ≤ n * N := Nat.le_mul_of_pos_left _ n1
  have e : n * N * (Dyadic.tapeBits X + K) = n * N * Dyadic.tapeBits X + n * N * K :=
    Nat.mul_add _ _ _
  have a3 : Dyadic.tapeBits X ≤ n * N * Dyadic.tapeBits X := Nat.le_mul_of_pos_left _ hnN
  have a4 : K ≤ n * N * K := Nat.le_mul_of_pos_left _ hnN
  have a5 : n * N ≤ n * N * (Dyadic.tapeBits X + K) := Nat.le_mul_of_pos_right _ h1
  have a6 : n * N * X ≤ n * N * Dyadic.tapeBits X := Nat.mul_le_mul_left _ f1
  have sn := size_le_self n; have sN := size_le_self N; have sX := size_le_self X
  have sK := size_le_self K
  simp only [LG, Lp]; omega

/-! ### Arithmetic -/

theorem arith_GK0 (P Mp B Lp L W : ℕ) (hP : P ≤ 4 + Mp)
    (hM : Mp ≤ 300 * (Lp + 1) * (Lp + 1) + 38 * blk L) (hLp : Lp ≤ L)
    (hB : B ≤ 2 + W * (4 * L + 7) + 35 * (2 * L + 3)) (hL : L ≤ 24 * W) (hW : 1 ≤ W) :
    P + (2 * W + 2) + (4 + B) ≤ 1000000 * (W * W + 1) := by
  have h1 : (L + 1) * (L + 1) ≤ (25 * W) * (25 * W) := Nat.mul_le_mul (by omega) (by omega)
  have h1' : (Lp + 1) * (Lp + 1) ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
  have e1 : (25 * W) * (25 * W) = 625 * (W * W) := by ring
  have e2 : 300 * (Lp + 1) * (Lp + 1) = 300 * ((Lp + 1) * (Lp + 1)) := by ring
  have h2 : W * (4 * L + 7) ≤ W * (96 * W + 7) := Nat.mul_le_mul_left _ (by omega)
  have e3 : W * (96 * W + 7) = 96 * (W * W) + 7 * W := by ring
  have h3 : W ≤ W * W := Nat.le_mul_self W
  simp only [blk] at hM
  omega

theorem arith_GM (P Mp B Lp L W Q m : ℕ) (hP : P ≤ 4 + Mp)
    (hM : Mp ≤ 300 * (Lp + 1) * (Lp + 1) + 38 * blk L) (hLp : Lp ≤ L)
    (hB : B ≤ 200 * (Q + 1) * (L + 1)) (hQ : Q ≤ 2 * W) (hm : m ≤ W) (hL : L ≤ 24 * W)
    (hW : 1 ≤ W) :
    P + (2 * m + 2) + (3 + B) ≤ 1000000 * (W * W + 1) := by
  have h1 : (L + 1) * (L + 1) ≤ (25 * W) * (25 * W) := Nat.mul_le_mul (by omega) (by omega)
  have h1' : (Lp + 1) * (Lp + 1) ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
  have e1 : (25 * W) * (25 * W) = 625 * (W * W) := by ring
  have e2 : 300 * (Lp + 1) * (Lp + 1) = 300 * ((Lp + 1) * (Lp + 1)) := by ring
  have h2 : (Q + 1) * (L + 1) ≤ (3 * W) * (25 * W) := Nat.mul_le_mul (by omega) (by omega)
  have e3 : (3 * W) * (25 * W) = 75 * (W * W) := by ring
  have e4 : 200 * (Q + 1) * (L + 1) = 200 * ((Q + 1) * (L + 1)) := by ring
  have h3 : W ≤ W * W := Nat.le_mul_self W
  simp only [blk] at hM
  omega

/-! ### Running time -/

/-- The exact time of the machine, by parameters. -/
noncomputable def stepsG (n N K X : ℕ) : ℕ :=
  exactTime preG (T0G n N K X) + (2 * (run preG (T0G n N K X) 10).length + 2) +
    exactTime postG (Function.update (run preG (T0G n N K X)) 11
      (List.replicate (run preG (T0G n N K X) 10).length false))

theorem sampSteps_eqG (component : Circuit.Component) (hin : component.inputs = [])
    (n N K X : ℕ) :
    sampSteps component preG 11 postG mSG [n, N, K, X] = stepsG n N K X := by
  simp only [sampSteps, mSG, inputStore_gauss component hin, stepsG, List.getD_cons_zero,
    List.getD_cons_succ]

theorem stepsG_zero (h : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)) : stepsG n N K X ≤ 14 := by
  obtain ⟨h1, h2⟩ := preG_zero h
  have h3 := (postG_zero h).2
  have hlen : (T0G n N K X 10).length = 0 := rfl
  simp only [stepsG, h1, hlen, List.replicate_zero, update_T0G_nil]
  omega

theorem stepsG_main (hn : n ≠ 0) (hN : N ≠ 0) (hKX : K = 0 → X ≠ 0) :
    stepsG n N K X ≤ 1000000 * ((n * N * (Dyadic.tapeBits X + K)) *
        (n * N * (Dyadic.tapeBits X + K)) + 1) ∧
      (n * N * (Dyadic.tapeBits X + K)) * (n * N * (Dyadic.tapeBits X + K)) ≤
        stepsG n N K X := by
  obtain ⟨hr, hpu, -⟩ := preG_main hn hN hKX
  obtain ⟨-, hmS, hmt⟩ := mainPre_spec n N K X
  obtain ⟨f1, -⟩ := tapeBits_facts X
  have hlen : (SG n N K X 10).length = n * N * Dyadic.tapeBits X := by simp [SG]
  have h1 : 1 ≤ Dyadic.tapeBits X + K := by
    by_cases hK : K = 0
    · have := Nat.one_le_iff_ne_zero.mpr (hKX hK); omega
    · have := Nat.one_le_iff_ne_zero.mpr hK; omega
  have hLG := LG_le hn hN h1
  have n1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have N1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hnN : 1 ≤ n * N := Nat.mul_le_mul n1 N1
  have hW : 1 ≤ n * N * (Dyadic.tapeBits X + K) := Nat.mul_le_mul hnN h1
  have hLp : Lp n N K X ≤ LG n N K X := by simp only [LG]; omega
  have hmY : n * N * Dyadic.tapeBits X ≤ n * N * (Dyadic.tapeBits X + K) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only [stepsG, hr]
  rw [hlen]
  set l := List.replicate (n * N * Dyadic.tapeBits X) false with hl'
  have hl : l.length = n * N * Dyadic.tapeBits X := by simp [hl']
  have hL : maxLen (Function.update (SG n N K X) 11 l) ≤ LG n N K X :=
    maxLen_update_le _ _ _ hmS (by rw [hl]; simp only [LG]; omega)
  by_cases hK : K = 0
  · obtain ⟨-, hq⟩ := postG_K0 hn hN hK (hKX hK) l
    obtain ⟨-, t1, t2⟩ := postK0G_spec hl hL
    rw [hq]
    subst hK
    simp only [Nat.add_zero] at hLG hW ⊢
    generalize exactTime preG (T0G n N 0 X) = P at hpu ⊢
    generalize exactTime mainPre (T0G n N 0 X) = Mp at hpu hmt
    generalize exactTime postK0G _ = B at t1 t2 ⊢
    generalize LG n N 0 X = L at hmt hLp t1 hLG
    generalize Lp n N 0 X = L0 at hmt hLp
    generalize n * N * Dyadic.tapeBits X = W at t1 t2 hLG hW ⊢
    have := arith_GK0 P Mp B L0 L W hpu hmt hLp t1 hLG hW
    constructor <;> omega
  · obtain ⟨-, hq⟩ := postG_main hn hN hK l
    obtain ⟨t1, t2⟩ := time_postMainG (Nat.one_le_iff_ne_zero.mpr hK) hl hL
    rw [hq]
    have hQ : n * N * (Dyadic.tapeBits X + K + 1) ≤ 2 * (n * N * (Dyadic.tapeBits X + K)) := by
      have e : n * N * (Dyadic.tapeBits X + K + 1) =
          n * N * (Dyadic.tapeBits X + K) + n * N := by ring
      have : n * N ≤ n * N * (Dyadic.tapeBits X + K) := Nat.le_mul_of_pos_right _ h1
      omega
    generalize exactTime preG (T0G n N K X) = P at hpu ⊢
    generalize exactTime mainPre (T0G n N K X) = Mp at hpu hmt
    generalize exactTime postMainG _ = B at t1 t2 ⊢
    generalize LG n N K X = L at hmt hLp t1 hLG
    generalize Lp n N K X = L0 at hmt hLp
    generalize n * N * (Dyadic.tapeBits X + K + 1) = Q at t1 hQ
    generalize n * N * Dyadic.tapeBits X = m at hmY ⊢
    generalize n * N * (Dyadic.tapeBits X + K) = W at t2 hLG hW hQ hmY ⊢
    have := arith_GM P Mp B L0 L W Q m hpu hmt hLp t1 hQ hmY hLG hW
    constructor <;> omega

/-- **The exact time is `Θ(cost)`** for `cost = (n N (tapeBits X + K))²`. -/
theorem tight_gauss (component : Circuit.Component) (hin : component.inputs = [])
    (hp : component.params.length = 4) (cost : Size)
    (hcost : ∀ n N K X, cost.eval 0 (component.env [n, N, K, X]) =
      n * N * (Dyadic.tapeBits X + K) * (n * N * (Dyadic.tapeBits X + K))) :
    ∃ C, 0 < C ∧ ∀ ps, ps.length = component.params.length →
      sampSteps component preG 11 postG mSG ps ≤ C * (cost.eval 0 (component.env ps) + 1) ∧
        cost.eval 0 (component.env ps) ≤ C * sampSteps component preG 11 postG mSG ps := by
  refine ⟨1000000, by omega, fun ps hps => ?_⟩
  rw [hp] at hps
  match ps, hps with
  | [n, N, K, X], _ =>
  rw [hcost, sampSteps_eqG component hin]
  by_cases hz : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)
  · have h := stepsG_zero hz
    have hc : n * N * (Dyadic.tapeBits X + K) = 0 := by
      rcases hz with h | h | ⟨h, h'⟩
      · simp [h]
      · simp [h]
      · simp [h, h', Dyadic.tapeBits]
    rw [hc]
    constructor
    · omega
    · simp
  push Not at hz
  obtain ⟨hn, hN, hKX⟩ := hz
  obtain ⟨h1, h2⟩ := stepsG_main hn hN hKX
  exact ⟨h1, h2.trans (Nat.le_mul_of_pos_left _ (by omega))⟩

end SigabaNeo.ComponentMachines.Gaussian
