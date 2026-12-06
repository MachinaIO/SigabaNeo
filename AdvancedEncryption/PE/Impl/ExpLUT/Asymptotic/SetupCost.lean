import PE.Impl.ExpLUT.Asymptotic.FamilyPolynomial
import PE.Impl.ExpLUT.Prog.SetupConf
import PE.Impl.ExpLUT.Asymptotic.SetupDegree

/-! # Polynomial cost of the compiled ExpLUT setup machine -/

set_option maxHeartbeats 2000000

namespace AdvancedEncryption.ExpLUT.Asymptotic

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.Sym
open Prog AdvancedEncryption.RingBTVW.Prog
open AdvancedEncryption.RingBTVW.Family (PolyEnv)

private def scratch (D : Dims) : ℕ :=
  (D.mb + nB2 D + nH D + nA D + nA0 D + nAin D + nAaut D + 2 + D.K + 1) * (D.N*D.K)

private noncomputable def top (D : Dims) : ℕ :=
  sT D (binSampler D).B (scratch D) + 7*D.K + 2^11 + D.K*(D.N*D.K) + D.mb*D.K*(D.N*D.K)

private theorem members (D : Dims) {x : ℕ}
    (hx : x ∈ [D.mb, nB2 D, nH D, nA D, nA0 D, nAin D, nAaut D, 2, D.K]) :
    x*(D.N*D.K) ≤ scratch D := by
  apply Nat.mul_le_mul_right
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  omega

private theorem scratch_ge (D : Dims) : D.N*D.K ≤ scratch D := by
  unfold scratch
  exact Nat.le_mul_of_pos_left _ (by omega)

private theorem bounds (D : Dims) : SetupBounds D (binSampler D).B (2^11) (scratch D) (top D) := by
  have h := scratch_ge D
  have hp := NK_pos D
  have hb : (binSampler D).B = bEntB D.N D.K := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact members D (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
  · rw [hb]; simp [bEntB, bCoin, bZeros, Bnd.count, Bnd.prim, Bnd.seq]; omega
  · rw [hb]; simp [bEntB, bCoin, bZeros, Bnd.count, Bnd.prim, Bnd.seq]; omega
  all_goals unfold top; omega

/-- An all-size upper bound for the actual clock plus the transition table. -/
theorem setup_cost_degree : PolyCost (fun n => (setupMP (binSampler (dims n))).cost) 17 := by
  have hN : PolyCost (fun n => (dims n).N) 2 := ⟨2^24,ring_degree_upper⟩
  have hK : PolyCost (fun n => (dims n).K) 1 :=
    ⟨65536,fun n => by simp [dims,modulusBits]⟩
  have hu : PolyCost (fun n : ℕ => n+1) 1 := ⟨1, by simp⟩
  have hm : PolyCost (fun n => (dims n).mb) 3 := by
    change PolyCost (fun n => 3*((dims n).N*(dims n).K)+408*(n+1)) 3
    exact ((PolyCost.const 3).mul (hN.mul hK)).add ((PolyCost.const 408).mul hu)
  have hs : PolyCost (fun n => scratch (dims n)) 6 := by
    simp only [scratch,nB2_eq,nH_eq,nA_eq,nA0_eq,nAin_eq,nAaut_eq,
      show ∀ n, (dims n).b = 22 from fun _ => rfl]
    apply PolyCost.weaken
    · setup_poly_cost
    · decide
  have ht : PolyCost (fun n => top (dims n)) 7 := by
    unfold top sT
    have es (n) : (binSampler (dims n)).B.s = 0 := by
      change (bEntB _ _).s = 0
      simp [bEntB,bZeros,bCoin,Bnd.seq,Bnd.prim,Bnd.count]
    simp only [es,Nat.mul_zero,Nat.add_zero]
    apply PolyCost.weaken
    · setup_poly_cost
    · decide
  have tm := setup_bound_degree hN hK hm hs ht
  have clock : PolyCost (fun n => (setupMP (binSampler (dims n))).time) 17 := by
    apply tm.mono
    intro n
    have h := time_setupMP_le (binSampler (dims n)) (bounds (dims n)) nInS_le
    rw [setupTF_eq] at h
    exact h
  let m (n : ℕ) := scratch (dims n)
  have counts (n) : SetupCounts (dims n) (m n) :=
    fun _ hx => (members _ hx).trans_lt (Nat.lt_two_pow_self)
  have sam (n) : (binSampler (dims n)).P.size ≤ 195*m n+2072 :=
    size_entB_le ((Nat.sub_le _ _).trans_lt ((scratch_ge _).trans_lt Nat.lt_two_pow_self))
  let fac (n : ℕ) := 195*m n+2072+34*(195*m n+36)+2000004
  have desc : PolyCost (fun n => (setupMP (binSampler (dims n))).descLen) 12 := by
    apply PolyCost.mono (g := fun n => 6 * fac n * 3^128 * (4+4*128+fac n))
    · unfold fac m
      apply PolyCost.weaken
      · setup_poly_cost
      · decide
    · intro n
      apply (descLen_setupMP_le (binSampler (dims n)) (counts n)).trans
      dsimp only [fac]
      gcongr <;> apply sam
  exact clock.add desc

theorem polynomial_setup_cost : PolynomiallyBounded (fun n => (setupMP (binSampler (dims n))).cost) := by
  obtain ⟨C, hC⟩ := setup_cost_degree
  exact Cslib.polynomiallyBounded_iff_le.mpr ⟨C, 17, hC⟩

theorem polynomial_setup_time : PolynomiallyBounded (fun n => (setupMP (binSampler (dims n))).time) :=
  PolynomiallyBounded.mono_of_le polynomial_setup_cost (fun _ => Nat.le_add_right ..)

theorem polynomial_setup_description : PolynomiallyBounded (fun n => (setupMP (binSampler (dims n))).descLen) :=
  PolynomiallyBounded.mono_of_le polynomial_setup_cost (fun _ => Nat.le_add_left ..)

end AdvancedEncryption.ExpLUT.Asymptotic
