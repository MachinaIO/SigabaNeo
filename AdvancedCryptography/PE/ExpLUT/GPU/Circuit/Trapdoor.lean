import PE.ExpLUT.GPU.Circuit.RingSpec
import PE.ExpLUT.GPU.Circuit.Draw

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices
open SigabaNeo.Lattices.GPU (draw drawPort)
open Fixed Hardware Cslib
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! # mxx.trapdoor_sample

One independent binary constant polynomial per matrix entry. Its low
coefficient bit is the coin. All other coefficient bits are zero. -/

structure Trapdoor where
  d : RingSpec
  rows : ℕ
  pos : 0 < rows

namespace Trapdoor
variable (p : Trapdoor)

def entries := p.rows*p.d.k
def element := p.d.k*p.d.degree
def width : Width :=
  ⟨p.element*p.entries,Nat.mul_pos (Nat.mul_pos p.d.positive p.d.pos) (Nat.mul_pos p.pos p.d.positive)⟩

def count := bytesFor p.entries
theorem count_pos : 0 < p.count := bytesFor_pos (Nat.mul_pos p.pos p.d.positive)

def gates {C : Context} (r : Word C (8*p.count)) : Word C p.width.n :=
  Word.collectBlocks (fun i => ((r.slice 0 p.entries).slice i 1).slice 0 p.element) p.entries

def trapdoorSample : Subcircuit [] [.uint p.width] :=
  draw ⟨"TrapdoorSample",by decide⟩ p.count_pos p.width p.gates

def matrix (r : Tape p.entries) : BitVec p.width.n :=
  Unsigned.pack p.entries (fun i =>
    BitVec.ofNat p.element (((BitVec.ofFin r).extractLsb' i 1).toNat))

def output (r : Tape p.entries) : Env [.uint p.width] := .cons ⟨p.matrix r⟩ .nil

def trapdoorSampleGPU : Controller [] [.uint p.width] where
  coinBytes := p.count
  program _ b := (drawBits p.entries b).map p.output

theorem entry_bit (r : Tape p.entries) (i : Fin p.entries) :
    (Unsigned.blockAt p.element (p.matrix r) i).toNat = ((BitVec.ofFin r).extractLsb' i 1).toNat := by
  have pos : 0 < p.element := Nat.mul_pos p.d.positive p.d.pos
  have he := Unsigned.blockAt_pack (fun j => BitVec.ofNat p.element
    (((BitVec.ofFin r).extractLsb' j 1).toNat)) i i.isLt
  refine (congrArg BitVec.toNat he).trans ?_
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact (BitVec.isLt _).trans_le (Nat.pow_le_pow_right (by decide) pos)

theorem gates_exact {C : Context} (r : Word C (8*p.count)) (x : C.Input) :
    p.matrix ((r.bits x).extractLsb' 0 p.entries).toFin = (p.gates r).bits x := by
  apply Unsigned.block_ext (w := p.element) (n := p.entries)
  intro i hi
  rw [matrix,Unsigned.blockAt_pack _ _ hi]
  exact Eq.trans (b := (((r.slice 0 p.entries).slice i 1).slice 0 p.element).bits x) (by
    rw [Word.bits_slice,Word.bits_slice,Word.bits_slice]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_ofNat]
    rfl) (Word.blockAt_collect (fun j => ((r.slice 0 p.entries).slice j 1).slice 0 p.element) x i hi).symm

theorem trapdoorSample_correct : p.trapdoorSampleGPU.Correct p.trapdoorSample := by
  have hc := p.count_pos
  let u := drawPort p.count_pos
  have h : p.trapdoorSample.circuit.coins = 8*p.count :=
    (Unsigned.draw_coins ⟨"TrapdoorSample",by decide⟩ (out := p.width) (p.gates u)).trans (by omega)
  refine ⟨h,?_⟩
  intro x r
  let y : (Unsigned.random (8*p.count-1+1)).Input := r.extractLsb' 0 (8*p.count-1+1)
  have hy : u.bits y = r.cast h := by
    unfold u drawPort
    rw [Word.bits_cast]
    change (r.extractLsb' 0 (8*p.count-1+1)).cast _ = _
    rw [BitVec.extractLsb'_eq_cast (by omega),BitVec.cast_cast]
  have he := p.gates_exact u y
  rw [hy] at he
  change ((drawBits p.entries (tapeBytes (r.cast h).toFin)).map p.output).eval = _
  rw [LaunchPlan.eval_map]
  refine Eq.trans (congrArg p.output (drawBits_exact p.entries (r.cast h).toFin)) ?_
  exact congrArg (fun t => Bundle.cons (Val.mk (t := .uint p.width) t) .nil) he

theorem trapdoorSample_distribution (x : Env []) :
    (uniformCoinBytes p.count).map (p.trapdoorSampleGPU.run x) = p.trapdoorSample.circuit.law x :=
  p.trapdoorSample_correct.distribution x

theorem trapdoorSample_law (x : Env []) :
    p.trapdoorSample.circuit.law x = (Probability.PMF.uniformOfFintype (Tape p.entries)).map p.output := by
  rw [← p.trapdoorSample_distribution x,← drawBits_law,PMF.map_comp]
  apply congrArg (fun f => (uniformCoinBytes p.count).map f)
  funext b
  exact LaunchPlan.eval_map _ _

theorem trapdoorSample_count (x : Env []) (b : ByteArray) (w : Artifact → ℕ) :
    (p.trapdoorSampleGPU.program x b).count w = p.count * w explutCoinArt := by
  change ((drawBits p.entries b).map p.output).count w = _
  rw [LaunchPlan.count_map,drawBits,LaunchPlan.count_map,readCoins_count]
  rfl

end Trapdoor

end AdvancedCryptography.ExpLUT.GPU
