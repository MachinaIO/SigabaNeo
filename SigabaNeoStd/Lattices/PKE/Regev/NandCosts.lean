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

def gateCosts : List (String × Size) :=
  let eta := Size.kappa + 1
  let d := eta ^ 3
  let w := 20 + 6 * Size.logK
  let m := (d + 1) * w + Size.kappa + 8
  let add := 5 + (19 + 6 * Size.logK) * 9
  let dot := d * (w * (w * 2 + add) + add)
  let bitDot := m * (w * 2 + add)
  [("KeyGen", m * (eta * add + eta * add + 10 * w) + m * (dot + add)),
   ("Enc", d * bitDot + (bitDot + add)),
   ("Dec", dot + 10 * w + add)]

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

/-- These costs hold even before taking the eventual equivalence class. -/
theorem gateCosts_exact : HasNandCosts (fun _ ↦ regev.algorithms.map Algorithm.name)
    (fun name k ↦ (Compiler.standard regev k name).work) gateCosts := by
  intro row hr
  simp only [gateCosts, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> apply Filter.Eventually.of_forall <;> intro k <;>
    refine ⟨rfl, ?_⟩
  all_goals
    have hw : width k ≠ 0 := by rw [width_eq]; omega
    have pred : width k - 1 = 19 + 6 * Nat.clog 2 (k + 2) := by rw [width_eq]; omega
    simp only [keyGen_work, enc_work, dec_work, Block.cbd, Block.popcount, Block.matVec,
      Block.tMatVec, Block.maskDot, Block.decrypt, Block.batch_work, Block.fold_work,
      Block.binary_work, Block.seq_work, Block.wire_work, Block.wires_work, Block.constant_work,
      Block.bitDot_work, Block.dot_work, Block.sub_work, Block.add_work, ite_eq_right hw, pred,
      Nat.zero_add, Nat.add_zero]
    simp only [BitPKE.rows, BitPKE.dim, BitPKE.noise, width_eq, Size.eval_pow, Size.eval, Size.logK]

end SigabaNeo.Lattices.PKE.Regev
