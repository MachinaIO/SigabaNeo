import SigabaNeoStd.Circuit.Asymptotic
import SigabaNeoStd.Circuit.Direct.Compiler.Schedule
import SigabaNeoStd.Circuit.Direct.Work
import SigabaNeoStd.Lattices.PKE.Regev.RunBase

/-! # Exact NAND counts for all three Regev algorithms

The formulas count the submitted standard networks. The oracle calls, randomness,
packing, framing and other wiring contribute no NANDs. All arithmetic below is
accounted for by the actual block schedules.
-/

namespace SigabaNeo.Lattices.PKE.Regev
open SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open BitPKE (dim width rows noise)

namespace Gates

private def eta : Size := Size.kappa + 1
private def d : Size := eta ^ 3
private def w : Size := 20 + 6 * Size.logK
private def m : Size := (d + 1) * w + Size.kappa + 8
private def add : Size := 5 + (19 + 6 * Size.logK) * 9
private def dot : Size := d * (w * (w * 2 + add) + add)
private def bitDot : Size := m * (w * 2 + add)

def keyGen : Size := m * (eta * add + eta * add + 10 * w) + m * (dot + add)
def enc : Size := d * bitDot + (bitDot + add)
def dec : Size := dot + 10 * w + add

end Gates

set_option maxHeartbeats 650000
set_option maxRecDepth 10000

private theorem keyGen_work (k : ℕ) :
    (Compiler.standard regev k "KeyGen").work =
      (Block.cbd (rows k) (width k) (noise k)).work +
      (Block.matVec (rows k) (dim k) (width k)).work := by
  change ((Compiler.emit regev k library kgBody).make (regev.sizeEnv k)).work = _
  generalize he : regev.sizeEnv k = e at ⊢
  simp only [kgBody, Compiler.emit, Compiler.emitAll, Compiler.Template.seq, Plan.seq_work]
  change 0 + (0 + (0 + ((Block.cbd (e "m") (e "K") (e "eta")).work +
    ((Block.matVec (e "m") (e "d") (e "K")).work + (0 + (0 + (0 + (0 + (0 + 0))))))))) = _
  simp only [← he, env_m, env_K, env_d, env_eta, Nat.zero_add, Nat.add_zero]

private theorem enc_work (k : ℕ) :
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

private theorem dec_work (k : ℕ) :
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

namespace Gates

/-- All three schedules have the stated counts at every index. -/
private theorem exact_counts (k : ℕ) :
    (Compiler.standard regev k "KeyGen").work = keyGen.evalK k ∧
    (Compiler.standard regev k "Enc").work = enc.evalK k ∧
    (Compiler.standard regev k "Dec").work = dec.evalK k := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    have hw : width k ≠ 0 := by rw [width_eq]; omega
    have pred : width k - 1 = 19 + 6 * Nat.clog 2 (k + 2) := by rw [width_eq]; omega
    simp only [keyGen_work, enc_work, dec_work, Block.cbd, Block.popcount, Block.matVec,
      Block.tMatVec, Block.maskDot, Block.decrypt, Block.batch_work, Block.fold_work,
      Block.binary_work, Block.seq_work, Block.wire_work, Block.wires_work, Block.constant_work,
      Block.bitDot_work, Block.dot_work, Block.sub_work, Block.add_work, ite_eq_right hw, pred,
      Nat.zero_add, Nat.add_zero]
    simp only [keyGen, enc, dec, bitDot, dot, add, m, w, d, eta, BitPKE.rows, BitPKE.dim,
      BitPKE.noise, width_eq, Size.evalK, Size.eval_pow, Size.eval, Size.logK]

theorem keyGen_exact (k : ℕ) : (Compiler.standard regev k "KeyGen").work = keyGen.evalK k :=
  (exact_counts k).1

theorem enc_exact (k : ℕ) : (Compiler.standard regev k "Enc").work = enc.evalK k :=
  (exact_counts k).2.1

theorem dec_exact (k : ℕ) : (Compiler.standard regev k "Dec").work = dec.evalK k :=
  (exact_counts k).2.2

end Gates

end SigabaNeo.Lattices.PKE.Regev
