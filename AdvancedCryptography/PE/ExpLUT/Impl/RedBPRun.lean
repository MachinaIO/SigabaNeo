import PE.ExpLUT.Impl.RedShapes
import PE.ExpLUT.Impl.RedBPRunTime

/-!
# `BPRun` on column primitives: running time and implementation

The machine of `BPRun⟨S, b, T, k⟩` (`BPRunTM.prog`): the setup, empty rounds over the words
`S`, `tab`, `xb`, `1^b`, `1^T` and `1^(b 2^b)`, then `T` steps of `b 2^b` table bits each, and
the outputs. Every round sweeps all words, so the time is `Θ(Mc²)` for
`Mc = T 2^b b + b 2^b + T + b + 8 k + ⌈log₂ S⌉ + 1`.
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words SigabaNeo.ComponentMachines.Shift SigabaNeo.ComponentMachines.RingArithmetic
open AdvancedCryptography.ExpLUT.Arch

namespace BPRunTM

theorem canon_eq (S b T k : ℕ) :
    canon BPRun 31 [S, b, T, k] =
      ofList (l0 (Component.bitsBE (Nat.size S) S) (Component.bitsBE (Nat.size b) b) (Component.bitsBE (Nat.size T) T)
        (Component.bitsBE (Nat.size k) k) ((List.replicate (T * 2 ^ b) 0).flatMap (Component.bitsBE b))
        ((List.replicate k 0).flatMap (Component.bitsBE 8))) := by
  rw [canon, show BPRun.zeroInputs [S, b, T, k] = [List.replicate (T * 2 ^ b) 0,
    List.replicate k 0] by simp [Component.zeroInputs, BPRun, pt, Component.env, Size.eval, List.lookup],
    inputStore_eq]

theorem bitsVal_pw (a1 : List Bool) (b : ℕ) : bitsVal (pw a1 b) = bitsVal a1 * 2 ^ b := by
  rw [pw, bitsVal_append, Words.bitsVal_replicate_false]
  simp

theorem pads_ge (s : Tape.Store 31) (h24 : s 24 = []) :
    (s 0).length * (2 * (s 0).length + 4) + (s 4).length * (2 * (s 4).length + 4) +
      (s 5).length * (2 * (s 5).length + 4) + (s 17).length * (2 * (s 17).length + 4) +
      (s 20).length * (2 * (s 20).length + 4) + (s 21).length * (2 * (s 21).length + 4) ≤
      exactTime pads s := by
  have hp : ∀ X : Fin 31, run (padP 24 X 25) s = s := fun X => run_padP _ _ _ s h24
  simp only [pads, seqs, exactTime_seq, hp]
  have := padP_ge 24 0 25 (by decide) (by decide) s
  have := padP_ge 24 4 25 (by decide) (by decide) s
  have := padP_ge 24 5 25 (by decide) (by decide) s
  have := padP_ge 24 17 25 (by decide) (by decide) s
  have := padP_ge 24 20 25 (by decide) (by decide) s
  have := padP_ge 24 21 25 (by decide) (by decide) s
  omega

/-- The bound on every word. -/
def B (S b T k : ℕ) : ℕ :=
  T * 2 ^ b * b + b * 2 ^ b + 2 * b + T + 8 * k + Nat.size S + Nat.size b + Nat.size T +
    Nat.size k + 1

/-- `Mc`. -/
def Mc (S b T k : ℕ) : ℕ := T * 2 ^ b * b + b * 2 ^ b + T + b + 8 * k + Nat.clog 2 S + 1

theorem sq7 (a b c d e f : ℕ) :
    (a + b + c + d + e + f + 1) ^ 2 ≤ 7 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + 1) := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((a : ℤ) - c), sq_nonneg ((a : ℤ) - d),
    sq_nonneg ((a : ℤ) - e), sq_nonneg ((a : ℤ) - f), sq_nonneg ((a : ℤ) - 1),
    sq_nonneg ((b : ℤ) - c), sq_nonneg ((b : ℤ) - d), sq_nonneg ((b : ℤ) - e),
    sq_nonneg ((b : ℤ) - f), sq_nonneg ((b : ℤ) - 1), sq_nonneg ((c : ℤ) - d),
    sq_nonneg ((c : ℤ) - e), sq_nonneg ((c : ℤ) - f), sq_nonneg ((c : ℤ) - 1),
    sq_nonneg ((d : ℤ) - e), sq_nonneg ((d : ℤ) - f), sq_nonneg ((d : ℤ) - 1),
    sq_nonneg ((e : ℤ) - f), sq_nonneg ((e : ℤ) - 1), sq_nonneg ((f : ℤ) - 1)]

theorem poly14 (M : ℕ) : (3 * M) * (300 * M + 900) ≤ 2700 * ((M + 1) * (M + 1)) := by
  nlinarith

theorem upper_arith {M b T x0 x1 x2 N Rv E : ℕ} (h0 : x0 ≤ M) (h1 : x1 + b ≤ M) (h2 : x2 ≤ M)
    (hT : T ≤ M) (hTb : T * b + b ≤ M) (hN : N ≤ M) (hTR : T * (b + N + 1) ≤ 3 * M)
    (hR : Rv ≤ (b + N + 1) * (300 * M + 900))
    (hE : E ≤ 3 * (2 * M + 3) + 20 * (x1 + b + 1) * (M + 1) + 20 * (x2 + T + 1) * (M + 1) +
      (2 * M + 5 + b * (4 * M + 9)) + 20 * (x1 + b + N + 1) * (M + 1) + 10 * (2 * M + 3) +
      (2 + (T + T * b) * (4 * M + 9)) + (4 * M + 8 + b * (4 * M + 9)) +
      (4 * M + 8 + x0 * (10 * M + 20)) + 6 * (2 * M + 5 + M * (4 * M + 7)) +
      ((2 * M + 3) + (2 + T * (2 * M + 4 + Rv))) + 33 * (2 * M + 3)) :
    E ≤ 5000 * ((M + 1) * (M + 1)) := by
  have hQ : M + 1 ≤ (M + 1) * (M + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have g2 : 20 * (x1 + b + 1) * (M + 1) ≤ 20 * ((M + 1) * (M + 1)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have g3 : 20 * (x2 + T + 1) * (M + 1) ≤ 20 * ((2 * M + 1) * (M + 1)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have g3' : (2 * M + 1) * (M + 1) ≤ 2 * ((M + 1) * (M + 1)) := by ring_nf; omega
  have g4 : b * (4 * M + 9) ≤ M * (4 * M + 9) := Nat.mul_le_mul_right _ (by omega)
  have g4' : M * (4 * M + 9) ≤ 9 * ((M + 1) * (M + 1)) := by ring_nf; omega
  have g5 : 20 * (x1 + b + N + 1) * (M + 1) ≤ 20 * ((2 * M + 1) * (M + 1)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have g7 : (T + T * b) * (4 * M + 9) ≤ (2 * M) * (4 * M + 9) :=
    Nat.mul_le_mul_right _ (by omega)
  have g7' : (2 * M) * (4 * M + 9) ≤ 18 * ((M + 1) * (M + 1)) := by ring_nf; omega
  have g9 : x0 * (10 * M + 20) ≤ M * (10 * M + 20) := Nat.mul_le_mul_right _ h0
  have g9' : M * (10 * M + 20) ≤ 20 * ((M + 1) * (M + 1)) := by ring_nf; omega
  have g10 : M * (4 * M + 7) ≤ 7 * ((M + 1) * (M + 1)) := by ring_nf; omega
  have h11 : T * Rv ≤ T * ((b + N + 1) * (300 * M + 900)) := Nat.mul_le_mul_left _ hR
  have h12 : T * ((b + N + 1) * (300 * M + 900)) = (T * (b + N + 1)) * (300 * M + 900) := by ring
  have h13 : (T * (b + N + 1)) * (300 * M + 900) ≤ (3 * M) * (300 * M + 900) :=
    Nat.mul_le_mul_right _ hTR
  have h14 : (3 * M) * (300 * M + 900) ≤ 2700 * ((M + 1) * (M + 1)) := poly14 M
  have h15 : T * (2 * M + 4) ≤ M * (2 * M + 4) := Nat.mul_le_mul_right _ hT
  have h16 : M * (2 * M + 4) ≤ 4 * ((M + 1) * (M + 1)) := by ring_nf; omega
  have h17 : T * (2 * M + 4 + Rv) = T * (2 * M + 4) + T * Rv := by ring
  omega

theorem lower_arith {x0 x1 x2 x3 b T m E : ℕ}
    (g : x0 * (2 * x0 + 4) + x1 * (2 * x1 + 4) + x3 * (2 * x3 + 4) + b * (2 * b + 4) +
      T * (2 * T + 4) + x2 * (2 * x2 + 4) ≤ E) (g0 : 3 ≤ E)
    (hm : m ≤ x0 + x1 + x3 + b + T + x2 + 1) : m * m ≤ 7 * E := by
  have h7 := sq7 x0 x1 x3 b T x2
  have hmm : m * m ≤ (x0 + x1 + x3 + b + T + x2 + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hm hm
  nlinarith

theorem steps_bounds (S b T k : ℕ) :
    exactTime prog (canon BPRun 31 [S, b, T, k]) ≤ 5000 * ((B S b T k + 1) * (B S b T k + 1)) ∧
      Mc S b T k * Mc S b T k ≤ 7 * exactTime prog (canon BPRun 31 [S, b, T, k]) := by
  rw [canon_eq]
  set a0 := Component.bitsBE (Nat.size S) S
  set a1 := Component.bitsBE (Nat.size b) b
  set a2 := Component.bitsBE (Nat.size T) T
  set a3 := Component.bitsBE (Nat.size k) k
  set TB := (List.replicate (T * 2 ^ b) 0).flatMap (Component.bitsBE b)
  set XB := (List.replicate k 0).flatMap (Component.bitsBE 8)
  have hb : bitsVal a1 = b := bitsVal_bitsBE_size b
  have hT : bitsVal a2 = T := bitsVal_bitsBE_size T
  have la0 : a0.length = Nat.size S := Component.length_bitsBE _ _
  have la1 : a1.length = Nat.size b := Component.length_bitsBE _ _
  have la2 : a2.length = Nat.size T := Component.length_bitsBE _ _
  have la3 : a3.length = Nat.size k := Component.length_bitsBE _ _
  have lTB : TB.length = T * 2 ^ b * b := by simp [TB]
  have lXB : XB.length = 8 * k := by simp [XB]; ring
  have hN : bitsVal (pw a1 b) = b * 2 ^ b := by rw [bitsVal_pw, hb]
  have sb := size_le_self b
  have sT := size_le_self T
  have sk := size_le_self k
  have hp1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hTb : T * b ≤ T * 2 ^ b * b := by
    have := Nat.mul_le_mul_left T hp1
    have := Nat.mul_le_mul_right b this
    simpa using this
  set M := B S b T k with hM
  simp only [B] at hM
  have hF : Fits a0 a1 a2 a3 TB XB b T M :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  have e := exactTime_split a0 a3 TB XB hb hT
  have hTN : T * (b * 2 ^ b) = T * 2 ^ b * b := by ring
  refine ⟨?_, ?_⟩
  · have q1 := BPRunTM.p1 hF
    have q2 := p2 hF hb
    have q3 := p3 hF hT
    have q4 := p4 hF
    have q5 := p5 hF
    have q6 := p6 hF
    have q7 := p7 hF
    have q8 := p8 hF
    have q9 := p9 hF
    have q10 := p10 hF
    have q11 := p11 hF
    have q12 := p12 hF
    have hR := cntU_R M b (bitsVal (pw a1 b))
    rw [hN] at q5 hR q11
    have hTR : T * (b + b * 2 ^ b + 1) ≤ 3 * M := by
      have := hF.t; have := hF.tb'
      have : T * (b + b * 2 ^ b + 1) = T * b + T * (b * 2 ^ b) + T := by ring
      omega
    refine upper_arith (x0 := a0.length) (x1 := a1.length) (x2 := a2.length) hF.a0 hF.a1b hF.a2
      hF.t hF.tb' (by have := hF.n; rwa [hN] at this) hTR hR ?_
    rw [e]
    omega
  · -- lower bound
    have hs24 : (ofList (L9 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) 24 = [] := rfl
    have g := pads_ge _ hs24
    have e0 : ((ofList (L9 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) 0).length = Nat.size S := la0
    have e4 : ((ofList (L9 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) 4).length = T * 2 ^ b * b :=
      lTB
    have e5 : ((ofList (L9 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) 5).length = 8 * k := lXB
    have e17 : ((ofList (L9 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) 17).length = b := by
      simp [L9, LS]
    have e20 : ((ofList (L9 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) 20).length = T := by
      simp [L9, LS]
    have e21 : ((ofList (L9 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) 21).length = b * 2 ^ b := by
      simp [L9, LS, hN]
    rw [e0, e4, e5, e17, e20, e21] at g
    have g0 := maxLen_le_exactTime prog charges (ofList (l0 a0 a1 a2 a3 TB XB) : Tape.Store 31)
    have hc := clog_le_size S
    have hmc : Mc S b T k ≤ Nat.size S + T * 2 ^ b * b + 8 * k + b + T + b * 2 ^ b + 1 := by
      simp only [Mc]; omega
    refine lower_arith (x0 := Nat.size S) (x1 := T * 2 ^ b * b) (x2 := b * 2 ^ b) (x3 := 8 * k)
      ?_ (by omega) hmc
    rw [e]
    omega

/-- The cost: `Mc²` for `Mc = T 2^b b + b 2^b + T + b + 8 k + ⌈log₂ S⌉ + 1`. -/
def mc : Size :=
  .add (.add (.add (.add (.add (.add (.mul (.mul "T" (.pow2 "b")) "b") (.mul "b" (.pow2 "b"))) "T")
    "b") (.mul 8 "k")) (.clog2 "S")) 1

/-- The cost `Mc²`. -/
def cost : Size := .mul mc mc

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = BPRun.params.length →
    exactTime prog (canon BPRun 31 ps) ≤ C * (cost.eval 0 (BPRun.env ps) + 1) ∧
      cost.eval 0 (BPRun.env ps) ≤ C * exactTime prog (canon BPRun 31 ps) := by
  refine ⟨100000, by norm_num, fun ps hps => ?_⟩
  match ps, hps with
  | [S, b, T, k], _ =>
    obtain ⟨h1, h2⟩ := steps_bounds S b T k
    have ev : cost.eval 0 (BPRun.env [S, b, T, k]) = Mc S b T k * Mc S b T k := rfl
    rw [ev]
    generalize exactTime prog (canon BPRun 31 [S, b, T, k]) = E at h1 h2 ⊢
    have hB : B S b T k + 1 ≤ 4 * Mc S b T k := by
      have := size_le_self b; have := size_le_self T; have := size_le_self k
      have := size_le_clog S
      simp only [B, Mc]; omega
    have hsq : (B S b T k + 1) * (B S b T k + 1) ≤ 16 * (Mc S b T k * Mc S b T k) := by
      have := Nat.mul_le_mul hB hB; nlinarith
    constructor <;> omega

end BPRunTM

/-- **`BPRun` on column primitives**: `T` steps, each `8` Horner rounds of the attribute byte and
a scan of the `b 2^b` bits of the table block, `Θ(Mc²)` steps for
`Mc = T 2^b b + b 2^b + T + b + 8 k + ⌈log₂ S⌉ + 1`. -/
def BPRun.tm : Impl BPRun :=
  progImpl BPRun BPRun.shaped BPRunTM.prog BPRunTM.cost BPRunTM.implements BPRunTM.charges BPRunTM.tight

end AdvancedCryptography.ExpLUT.Red
