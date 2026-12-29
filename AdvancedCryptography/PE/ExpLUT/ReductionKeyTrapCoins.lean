import PE.ExpLUT.ReductionKeyTrapLayout
import PE.ExpLUT.ReductionOracleSelMidCoins
import PE.ExpLUT.RunKeyGenLaw

/-!
# The box coins and the proposal

The first draws cover one short block each. The last draw covers all helper coordinates and
the last columns. Concatenating them in this order gives the coins of `proposal`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

open Cslib.Probability Samplers

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

def stream (n k : ℕ) (cs : List Bool) (i : ℕ) : List Bool :=
  if i < k then blk cs (i * n) n else []

theorem stream_succ (n k : ℕ) (cs : List Bool) (hl : cs.length = k * n + n) :
    (fun i ↦ if i = k then cs.drop (k * n) else stream n k (cs.take (k * n)) i) =
      stream n (k + 1) cs := by
  funext i
  rcases lt_trichotomy i k with hi | rfl | hi
  · rw [ite_eq_right hi.ne, stream, ite_eq_left hi, stream, ite_eq_left (by omega),
      Hide.blk_take cs (le_blk hi)]
  · rw [ite_eq_left rfl, stream, ite_eq_left (by omega), blk,
      List.take_of_length_le (by rw [List.length_drop]; omega)]
  · rw [ite_eq_right hi.ne', stream, ite_eq_right (by omega), stream, ite_eq_right (by omega)]

theorem run_drawsM {α : Type} (n k : ℕ) (P : (ℕ → List Bool) → NB α) :
    (KGB.drawsM (HB.coins n) k >>= P).run =
      (coins (k * n)).bind fun cs ↦ (P (stream n k cs)).run := by
  induction k generalizing P with
  | zero =>
    simp only [KGB.drawsM, pure_bind, Nat.zero_mul, coins, BitString.uniformList_zero,
      PMF.pure_bind]
    rw [show stream n 0 [] = fun _ ↦ [] by funext i; simp [stream]]
  | succ k ih =>
    simp only [KGB.drawsM, bind_assoc, pure_bind]
    rw [ih, Nat.succ_mul]
    simp only [run_HB_coins_bind]
    have h := BitString.uniformList_bind_split (k * n) n fun s t ↦
      (P (fun i ↦ if i = k then t else stream n k s i)).run
    refine h.symm.trans ?_
    refine SigabaNeo.Circuit.Ports.pmf_bind_congr _ fun cs hcs ↦ ?_
    rw [stream_succ n k cs (BitString.length_of_mem_support_uniformList hcs)]

theorem run_draws_tail {α : Type} (n k m : ℕ) (R : (ℕ → List Bool) → List Bool → α) :
    (KGB.drawsM (HB.coins n) k >>= fun g ↦ HB.coins m >>= fun t ↦ pure (R g t)).run =
      (coins (k * n + m)).map fun cs ↦
        some (R (stream n k (cs.take (k * n))) (cs.drop (k * n))) := by
  rw [run_drawsM, Hide.coins_split (k * n) m (fun s t ↦ some (R (stream n k s) t))]
  refine congrArg _ (funext fun s ↦ ?_)
  rw [run_HB_coins_bind]
  rfl

variable (D : Dims)

theorem bxr_blk (B : ℕ) (cs : List Bool) (o : ℕ) {r n : ℕ} (hr : r < n) :
    KGB.bxr D.N D.K B (blk cs (o * D.N * B) (n * D.N * B)) r =
      KGB.bxr D.N D.K B cs (o + r) := by
  unfold KGB.bxr
  congr 1
  funext j
  unfold block
  congr 2
  funext i
  have hj : r * D.N + j < n * D.N := lt_blk hr j.isLt
  have hi : B * (r * D.N + j) + i < n * D.N * B := by
    rw [Nat.mul_comm B]
    exact lt_blk hj i.isLt
  rw [bit_blk _ _ _ _ hi]
  congr 1
  ring

theorem bxr_drop (B : ℕ) (cs : List Bool) (o r : ℕ) :
    KGB.bxr D.N D.K B (cs.drop (o * D.N * B)) r = KGB.bxr D.N D.K B cs (o + r) := by
  unfold KGB.bxr
  congr 1
  funext j
  unfold block
  congr 2
  funext i
  unfold bit
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2
  ring

abbrev blockBits (B : ℕ) := D.mb * D.N * B

theorem pB_bxr (B : ℕ) (cs : List Bool) (x : PI D) :
    KGB.pB D B (stream (blockBits D B) (2 ^ D.b) (cs.take (2 ^ D.b * blockBits D B)))
      (cs.drop (2 ^ D.b * blockBits D B)) x = KGB.bxr D.N D.K B cs (pPos D x) := by
  cases x with
  | inl x =>
    obtain ⟨i, w⟩ := x
    have hi : i.val < 2 ^ D.b := i.isLt
    rw [KGB.pB, stream, ite_eq_left hi, Hide.blk_take cs (le_blk hi)]
    rw [show i.val * blockBits D B = (i.val * D.mb) * D.N * B by unfold blockBits; ring]
    exact bxr_blk D B cs (i.val * D.mb) w.isLt
  | inr x =>
    rw [show 2 ^ D.b * blockBits D B = (2 ^ D.b * D.mb) * D.N * B by unfold blockBits; ring]
    rcases x with ⟨i, j, c⟩ | c <;> exact bxr_drop D B cs (2 ^ D.b * D.mb) _

theorem pB_eq (B : ℕ) (cs : List Bool) :
    KGB.pB D B (stream (blockBits D B) (2 ^ D.b) (cs.take (2 ^ D.b * blockBits D B)))
      (cs.drop (2 ^ D.b * blockBits D B)) =
      famOf (piL D) (D.N * B) (boxRing D B) cs := by
  funext x
  rw [pB_bxr]
  apply Negacyclic.ext
  funext j
  rw [famOf_boxRing_coeff, idx_piL, KGB.bxr, Negacyclic.coeffs_ofCoeffs]
  congr 2
  ring

theorem length_coins (B : ℕ) :
    2 ^ D.b * blockBits D B + tailLen D * D.N * B = (piL D).length * D.N * B := by
  rw [length_piL, ← nLp_add]
  unfold blockBits
  ring

end AdvancedCryptography.ExpLUT.Red.Key.Trap
