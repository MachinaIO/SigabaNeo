import PE.ExpLUT.GPU.Circuit.Nets
import SigabaNeoStd.Circuit.Unsigned.Random

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices
open Fixed Hardware Cslib
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! # mxx.preimage_sample

The typed input ports contain the full MSK and the evaluated public
matrix. No success conditioning is applied to the joint output law. -/

namespace Preimage
variable (p : Preimage)

def randomBits := 8*bytesFor p.bits
abbrev context := Unsigned.randomPair p.inputWidth p.evalWidth (p.randomBits-1+1)
def input := Unsigned.randomLeft p.inputWidth p.evalWidth (p.randomBits-1+1)
def matrixInput := Unsigned.randomRight p.inputWidth p.evalWidth (p.randomBits-1+1)
def tape := Unsigned.randomTape p.inputWidth p.evalWidth (p.randomBits-1+1)

def network : p.Result p.context :=
  p.gates p.input p.matrixInput (p.tape.slice 0 p.bits)

def preimageSample : Subcircuit p.ports p.results :=
  Unsigned.randomInputs ⟨"PreimageSample",by decide⟩ (p.randomBits-1) p.resultWidth p.network

theorem coins : p.preimageSample.circuit.coins = 8*bytesFor p.bits := by
  have pos := bytesFor_pos p.bits_pos
  exact (Unsigned.randomInputs_coins ⟨"PreimageSample",by decide⟩ (out := p.resultWidth)
    (n := p.randomBits-1) p.network).trans (by unfold randomBits;omega)

theorem preimageSample_correct : p.preimageSampleGPU.Correct p.preimageSample := by
  refine ⟨p.coins,?_⟩
  intro e r
  let a : p.d.Packed p.Master := (e.get .here).data
  let f : p.d.Packed p.Evaluated := (e.get (.prev .here)).data
  let y : p.context.Input := (a,f,r.extractLsb' 0 (p.randomBits-1+1))
  have ht : p.tape.bits y = (r.cast p.coins).cast (by
      have := bytesFor_pos p.bits_pos
      unfold randomBits
      omega) := by
    apply BitVec.eq_of_toNat_eq
    change (r.extractLsb' 0 (p.randomBits-1+1)).toNat = _
    rw [BitVec.toNat_cast,BitVec.toNat_cast,BitVec.extractLsb'_eq_cast (by
      have := p.coins;have := bytesFor_pos p.bits_pos;unfold randomBits;omega),BitVec.toNat_cast]
  have eq := p.gates_eval p.input p.matrixInput (p.tape.slice 0 p.bits) y
  have low : (p.tape.slice 0 p.bits).bits y = (r.cast p.coins).extractLsb' 0 p.bits := by
    rw [Word.bits_slice,ht]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat,BitVec.toNat_cast,BitVec.extractLsb'_toNat]
  rw [low] at eq
  change p.preimageSampleGPU.run e (tapeBytes (r.cast p.coins).toFin) = _
  rw [preimageSample_run,drawBits_exact p.bits (r.cast p.coins).toFin]
  exact congrArg (fun z => Bundle.cons (Val.mk (t := .uint p.resultWidth) z) .nil) eq.symm

theorem preimageSample_distribution (e : Env p.ports) :
    (uniformCoinBytes (bytesFor p.bits)).map (p.preimageSampleGPU.run e) =
      p.preimageSample.circuit.law e :=
  p.preimageSample_correct.distribution e

theorem preimageSample_circuit_law (m : p.MSK) (f : p.Public) :
    p.preimageSample.circuit.law (p.encodeInputs m f) =
      (Probability.PMF.uniformOfFinset p.big p.big_nonempty).map
        (fun v => p.encodeKey (p.attempt m f v)) :=
  (p.preimageSample_distribution _).symm.trans (p.preimageSample_law m f)

end Preimage

end AdvancedCryptography.ExpLUT.GPU
