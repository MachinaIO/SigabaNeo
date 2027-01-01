import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Steps
import SigabaNeoStd.Machines.ComponentMachine.Sampler.CBD
import SigabaNeoStd.Lattices.Trapdoor.MP12.Tape

/-!
# The templates of the Gaussian sampler machine

After the templates of the sampler machines (`SpG`, the store `Sampler.Sp` on forty tapes),
`extraG` writes the templates and constants of the coefficient program and replaces the
template of the coins by `1^(n N tapeBits X)` (`SG`), within words of length `LG` and
`38 · 30 (L + 1)²` steps (`step_extraG`).
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler SigabaNeo.Lattices.Trapdoor.MP12

/-- The word `2^K − 2` in `K + 1` bits, as the machine computes it. -/
def QM1w (K : ℕ) : List Bool := (carryOp subBit (false :: rp true K) (rp false K ++ [true])).2

theorem length_QM1w (K : ℕ) : (QM1w K).length = K + 1 := by simp [QM1w]

theorem bitsVal_QM1w {K : ℕ} (hK : 1 ≤ K) : bitsVal (QM1w K) = 2 ^ K - 2 := by
  have h2 : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
  rw [QM1w, bitsVal_carryOp_sub_of_le (by simp) (by rw [bitsVal_q, bitsVal_coin]; simp; omega),
    bitsVal_q, bitsVal_coin]
  simp; omega

variable (n N K X : ℕ)

/-- The store after the templates of the sampler machines, on forty tapes. -/
def SpG : Store 40 := ofList [Wb n, Wb N, Wb K, Wb X, [], rp true (n * N), rp true X, rp true K,
  false :: rp true K, rp false (K + 1), rp true (n * N * X), [], [], [], [], [],
  rp false (n * N * K)]

/-- The store after all templates. -/
def SG : Store 40 := ofList [Wb n, Wb N, Wb K, Wb X, [], rp true (n * N), rp true X, rp true K,
  false :: rp true K, rp false (K + 1), rp true (n * N * Dyadic.tapeBits X), [], [], [], [], [],
  rp false (n * N * K), [], [], [], rp true (2 * X), rp true (4 * X),
  rp true (Dyadic.magnitudeBits X), rp true (8 * X * X), rp false (2 * X + 1),
  true :: rp false (2 * X), [true], QM1w K]

/-- A bound on every word while the templates are written. -/
def LG : ℕ := Lp n N K X + 6 * X + 8 * (X * X) + Dyadic.testBits X + X * Dyadic.testBits X +
  Dyadic.attemptBits X + Dyadic.tapeBits X + n * N * Dyadic.tapeBits X

/-- The templates and constants of the coefficient program. -/
def extraG : Prog 40 :=
  .seq (.prim (.copy 20 6)) <|
  .seq (appT 6 13 20) <|
  .seq (.prim (.copy 21 20)) <|
  .seq (appT 20 13 21) <|
  .seq (mulT 6 6 14 13 22) <|
  .seq (appT 20 13 22) <|
  .seq (mulT 6 6 14 13 23) <|
  .seq (appT 23 13 23) <|
  .seq (appT 23 13 23) <|
  .seq (appT 23 13 23) <|
  .seq (.prim (.copy 24 20)) <|
  .seq (.prim (.carry zeroOp 24 24)) <|
  .seq (.prim (.cons 24 false)) <|
  .seq (.prim (.copy 25 20)) <|
  .seq (.prim (.carry zeroOp 25 25)) <|
  .seq (.prim (.cons 25 true)) <|
  .seq (.prim (.cons 26 true)) <|
  .seq (.prim (.copy 27 8)) <|
  .seq (.prim (.copy 13 9)) <|
  .seq (.prim (.carry (sinOp true) 13 13)) <|
  .seq (.prim (.carry subBit 27 13)) <|
  .seq (.prim (.clear 13)) <|
  .seq (.prim (.copy 15 20)) <|
  .seq (appT 20 13 15) <|
  .seq (appT 20 13 15) <|
  .seq (mulT 21 15 14 13 17) <|
  .seq (mulT 6 17 14 13 18) <|
  .seq (.prim (.cons 19 true)) <|
  .seq (appT 22 13 19) <|
  .seq (appT 18 13 19) <|
  .seq (mulT 23 19 14 13 28) <|
  .seq (.prim (.clear 10)) <|
  .seq (mulT 5 28 14 13 10) <|
  .seq (.prim (.clear 15)) <|
  .seq (.prim (.clear 17)) <|
  .seq (.prim (.clear 18)) <|
  .seq (.prim (.clear 19))
    (.prim (.clear 28))

end SigabaNeo.ComponentMachines.Gaussian
