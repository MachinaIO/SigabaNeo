import PE.ExpLUT.GPU.Circuit.Coin
import SigabaNeoStd.GPU.Controller
import SigabaNeoStd.GPU.Prefix

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices SigabaNeo.Lattices.GPU
open Fixed Hardware Cslib
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! One independent byte per invocation. Truncation is at the high end
of the last byte and is included in the equality of probability laws. -/

def bytesFor (bits : ℕ) := (bits+7)/8

theorem bytesFor_le (bits : ℕ) : bits ≤ 8*bytesFor bits := by unfold bytesFor; omega

theorem bytesFor_pos {bits : ℕ} (hb : 0 < bits) : 0 < bytesFor bits := by unfold bytesFor; omega

def getByte (v : UInt8) : LaunchPlan (BitVec 8) :=
  (LaunchPlan.invoke coinGPU .lachesis .nil (oneByte v) rfl coin_correct.machine).map
    (fun z => (z.get .here).data)

theorem getByte_eval (v : UInt8) : (getByte v).eval = v.toBitVec := by
  rfl

def readCoins (n : ℕ) (b : ByteArray) : LaunchPlan (BitVec (8*n)) :=
  (LaunchPlan.batch fun i : Fin n => getByte (byteAt b i)).map fun bs =>
    Unsigned.pack n (fun i => if h : i < n then bs ⟨i,h⟩ else 0)

theorem readCoins_exact {n : ℕ} (r : Tape (8*n)) :
    (readCoins n (tapeBytes r)).eval = BitVec.ofFin r := by
  rw [readCoins,LaunchPlan.eval_map,LaunchPlan.eval]
  apply Unsigned.block_ext
  intro i hi
  rw [Unsigned.blockAt_pack _ _ hi,dite_eq_left hi]
  simp only [getByte_eval]
  exact WordOps.byte_slice (BitVec.ofFin r) i hi

theorem readCoins_count (n : ℕ) (b : ByteArray) (w : Artifact → ℕ) :
    (readCoins n b).count w = n * w explutCoinArt := by
  rw [readCoins,LaunchPlan.count_map,LaunchPlan.count]
  have hc (v : UInt8) : (getByte v).count w = w explutCoinArt := rfl
  simp [hc]

def drawBits (m : ℕ) (b : ByteArray) : LaunchPlan (Tape m) :=
  (readCoins (bytesFor m) b).map fun r => (r.extractLsb' 0 m).toFin

theorem drawBits_exact (m : ℕ) (r : Tape (8*bytesFor m)) :
    (drawBits m (tapeBytes r)).eval = ((BitVec.ofFin r).extractLsb' 0 m).toFin := by
  rw [drawBits,LaunchPlan.eval_map,readCoins_exact]

theorem drawBits_law (m : ℕ) :
    (uniformCoinBytes (bytesFor m)).map (fun b => (drawBits m b).eval) =
      Probability.PMF.uniformOfFintype (Tape m) := by
  rw [tapeBytes_map]
  simp only [drawBits_exact]
  exact prefix_law (bytesFor_le m)

end AdvancedCryptography.ExpLUT.GPU
