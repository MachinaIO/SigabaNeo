import SigabaNeoStd.Circuit.Asymptotic
import SigabaNeoStd.Circuit.Direct.Compiler.Schedule
import SigabaNeoStd.Circuit.Direct.Work
import SigabaNeoStd.Lattices.PKE.Regev.RunBase

/-! # Exact NAND counts for all three Regev algorithms

The formulas live in the submission. These lemmas reduce the three standard networks
to the blocks that actually use gates. Oracle calls, randomness, packing, framing and
other wiring contribute no NANDs.
-/

namespace SigabaNeo.Lattices.PKE.Regev
open SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open BitPKE (dim width rows noise)

set_option maxHeartbeats 650000
set_option maxRecDepth 10000

theorem keyGen_work (k : ℕ) :
    (Compiler.standard regev k "KeyGen").work =
      (Block.cbd (rows k) (width k) (noise k)).work +
      (Block.matVec (rows k) (dim k) (width k)).work := by
  change ((Compiler.emit regev k library kgBody).make (regev.sizeEnv k)).work = _
  generalize he : regev.sizeEnv k = e at ⊢
  simp only [kgBody, Compiler.emit, Compiler.emitAll, Compiler.Template.seq, Plan.seq_work]
  change 0 + (0 + (0 + ((Block.cbd (e "m") (e "K") (e "eta")).work +
    ((Block.matVec (e "m") (e "d") (e "K")).work + (0 + (0 + (0 + (0 + (0 + 0))))))))) = _
  simp only [← he, env_m, env_K, env_d, env_eta, Nat.zero_add, Nat.add_zero]

theorem enc_work (k : ℕ) :
    (Compiler.standard regev k "Enc").work =
      (Block.tMatVec (rows k) (dim k) (width k)).work +
      (Block.maskDot (rows k) (width k)).work := by
  have hp : regev.sizeEnv k "P" ≠ 0 := by
    rw [env_P, BitPKE.rows, width_eq]
    positivity
  change ((Compiler.emit regev k library encBody).make (regev.sizeEnv k)).work = _
  generalize he : regev.sizeEnv k = e at hp ⊢
  simp only [encBody, Compiler.emit, Compiler.emitAll, Compiler.Template.seq, Compiler.Template.loop,
    Compiler.Template.rounds, Size.eval, hp, ite_false, Plan.seq_work]
  change e "P" * 0 + (0 + (0 + (0 + (0 + ((Block.tMatVec (e "m") (e "d") (e "K")).work +
    ((Block.maskDot (e "m") (e "K")).work + (0 + (0 + (0 + 0))))))))) = _
  simp only [← he, env_m, env_d, env_K, Nat.mul_zero, Nat.zero_add, Nat.add_zero]

theorem dec_work (k : ℕ) :
    (Compiler.standard regev k "Dec").work = (Block.decrypt (dim k) (width k)).work := by
  have hs : regev.sizeEnv k "S" ≠ 0 := by
    rw [env_S, width_eq, BitPKE.dim]
    positivity
  have hc : regev.sizeEnv k "C" ≠ 0 := by
    rw [env_C, width_eq]
    positivity
  change ((Compiler.emit regev k library decBody).make (regev.sizeEnv k)).work = _
  generalize he : regev.sizeEnv k = e at hs hc ⊢
  simp only [decBody, Compiler.emit, Compiler.emitAll, Compiler.Template.seq, Compiler.Template.loop,
    Compiler.Template.rounds, Size.eval, hs, hc, ite_false, Plan.seq_work]
  change e "S" * 0 + (e "C" * 0 +
    (0 + (0 + (0 + ((Block.decrypt (e "d") (e "K")).work + (0 + 0)))))) = _
  simp only [← he, env_d, env_K, Nat.mul_zero, Nat.zero_add, Nat.add_zero]

/-- Check a formula from the submission against the block schedule at every index. -/
scoped macro "regev_cost " schedule:ident : tactic =>
  `(tactic| (
    refine Filter.Eventually.of_forall fun k ↦ ($schedule k).trans ?_
    have hw : width k ≠ 0 := by rw [width_eq]; omega
    have pred : width k - 1 = 19 + 6 * Nat.clog 2 (k + 2) := by rw [width_eq]; omega
    simp only [Block.cbd, Block.popcount, Block.matVec, Block.tMatVec, Block.maskDot, Block.decrypt,
      Block.batch_work, Block.fold_work, Block.binary_work, Block.seq_work, Block.wire_work,
      Block.wires_work, Block.constant_work, Block.bitDot_work, Block.dot_work, Block.sub_work,
      Block.add_work, ite_eq_right hw, pred, Nat.zero_add, Nat.add_zero]
    simp only [BitPKE.rows, BitPKE.dim, BitPKE.noise, width_eq, Size.eval_pow, Size.eval]))

end SigabaNeo.Lattices.PKE.Regev
