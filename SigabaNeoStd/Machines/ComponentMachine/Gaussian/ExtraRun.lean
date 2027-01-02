import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Extra

/-!
# Running the template program of the Gaussian sampler machine
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler SigabaNeo.Lattices.Trapdoor.MP12

/-- A blank tape of a store built from `SpG`. -/
local macro "lk" : tactic => `(tactic| simp [SpG])

/-- The effect of a primitive on a store built from `SpG`. -/
local macro "hr" : tactic =>
  `(tactic| simp [SpG, run_prim, Prim.apply, List.replicate_succ, carryOp_zeroOp_snd,
    carryOp_sinOp_snd, QM1w])

/-- The length of a template. -/
local macro "hl" : tactic => `(tactic| (simp [length_QM1w] <;> omega))

/-- The word a block appends to. -/
local macro "hv" : tactic => `(tactic| (simp [SpG] <;> omega))

/-- **The templates**: `extraG` maps `SpG` to `SG`. -/
theorem step_extraG (n N K X L : ℕ) (hL : LG n N K X ≤ L) :
    Step L (38 * blk L) extraG (SpG n N K X) (SG n N K X) := by
  have hL' := hL
  simp only [LG, Lp] at hL'
  have h8 : 8 * X * X = 8 * (X * X) := by ring
  have hmb : Dyadic.magnitudeBits X = X * X + 2 * X := rfl
  have hab : Dyadic.attemptBits X =
      1 + Dyadic.magnitudeBits X + X * Dyadic.testBits X := rfl
  have htb : Dyadic.testBits X = 4 * X * (6 * X) := by
    simp only [Dyadic.testBits, Dyadic.tripleBits]; ring
  have hY : Dyadic.tapeBits X = 8 * X * X * Dyadic.attemptBits X := rfl
  unfold extraG
  refine Step.cons (step_upd (.copy 20 6) _ 20 (rp true X) (by hr) (by hl)) ?_
  refine Step.cons (step_appT (by decide) _ (rp true (2 * X)) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_upd (.copy 21 20) _ 21 (rp true (2 * X)) (by hr) (by hl)) ?_
  refine Step.cons (step_appT (by decide) _ (rp true (4 * X)) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_mulT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (rp true (X * X)) (by lk) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_appT (by decide) _ (rp true (Dyadic.magnitudeBits X)) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_mulT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (rp true (X * X)) (by lk) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_appT (by decide) _ (rp true (2 * (X * X))) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_appT (by decide) _ (rp true (4 * (X * X))) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_appT (by decide) _ (rp true (8 * X * X)) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_upd (.copy 24 20) _ 24 (rp true (2 * X)) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.carry zeroOp 24 24) _ 24 (rp false (2 * X)) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.cons 24 false) _ 24 (rp false (2 * X + 1)) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.copy 25 20) _ 25 (rp true (2 * X)) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.carry zeroOp 25 25) _ 25 (rp false (2 * X)) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.cons 25 true) _ 25 (true :: rp false (2 * X)) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.cons 26 true) _ 26 ([true]) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.copy 27 8) _ 27 (false :: rp true K) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.copy 13 9) _ 13 (rp false (K + 1)) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.carry (sinOp true) 13 13) _ 13 (rp false K ++ [true]) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.carry subBit 27 13) _ 27 (QM1w K) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.clear 13) _ 13 ([]) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.copy 15 20) _ 15 (rp true (2 * X)) (by hr) (by hl)) ?_
  refine Step.cons (step_appT (by decide) _ (rp true (4 * X)) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_appT (by decide) _ (rp true (6 * X)) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_mulT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (rp true (Dyadic.testBits X)) (by lk) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_mulT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (rp true (X * Dyadic.testBits X)) (by lk) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_upd (.cons 19 true) _ 19 ([true]) (by hr) (by hl)) ?_
  refine Step.cons (step_appT (by decide) _ (rp true (Dyadic.magnitudeBits X + 1)) (by lk)
    (by simp [SpG, List.replicate_succ]) (by hl)) ?_
  refine Step.cons (step_appT (by decide) _ (rp true (Dyadic.attemptBits X)) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_mulT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (rp true (Dyadic.tapeBits X)) (by lk) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_upd (.clear 10) _ 10 ([]) (by hr) (by hl)) ?_
  refine Step.cons (step_mulT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (rp true (n * N * Dyadic.tapeBits X)) (by lk) (by lk) (by hv) (by hl)) ?_
  refine Step.cons (step_upd (.clear 15) _ 15 ([]) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.clear 17) _ 17 ([]) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.clear 18) _ 18 ([]) (by hr) (by hl)) ?_
  refine Step.cons (step_upd (.clear 19) _ 19 ([]) (by hr) (by hl)) ?_
  refine Step.last (step_upd (.clear 28) _ 28 ([]) (by hr) (by hl)) ?_
  funext i
  fin_cases i <;> simp [SpG, SG, Function.update_apply]

end SigabaNeo.ComponentMachines.Gaussian
