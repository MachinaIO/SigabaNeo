import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Ports
import SigabaNeoStd.Circuit.Unsigned.Random

/-!
# Preimage sampling on the Fixed ports

The key input is wired directly to the output of `trapdoorSample`.
The second port is the target, stored as 32-bit canonical coefficients.
The result uses the shared abort bit and signed 64-bit words. The
contract applies to generated keys and includes propagation of an
aborted key generation.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability Hardware Gates
open SigabaNeo.Fixed (Env Subcircuit)
open SigabaNeo.Fixed.Unsigned (Word Context randomPair randomInputs randomLeft randomRight randomTape)
open SigabaNeo.Lattices.Trapdoor.MP12 SigabaNeo.Lattices.Trapdoor.MP12.Profile

variable {b w : ℕ} {pub : Public w} {t : Secret w}

abbrev PreimageInputs (w : ℕ) : List SigabaNeo.Fixed.Ty := [.uint (keyWidth w), .uint targetWidth]
abbrev PreimageOutputs (w : ℕ) : List SigabaNeo.Fixed.Ty := [.uint (sampleWidth ((136+w)*1024))]

def preimageInput (k : Option (Public w × Secret w)) (u : Target) : Env (PreimageInputs w) :=
  .cons ⟨keyBits k⟩ (.cons ⟨coefficients u⟩ .nil)

private def replyBits (w : ℕ) (a : BitVec (1+64*((136+w)*1024))) : Env (PreimageOutputs w) :=
  .cons ⟨a⟩ .nil

def preimageOutput (z : Layout.Output ((136+w)*1024)) : Env (PreimageOutputs w) :=
  replyBits w (outputBits z)

noncomputable def readPreimageOutput (z : Env (PreimageOutputs w)) : Option (Generated.Coordinates w) :=
  (readOutputBits (z.get .here).data).read

theorem preimageOutput_read (h : Generated b pub t) (u : Target) (v : ByteArray) :
    readPreimageOutput (preimageOutput (Layout.output h u v)) = Layout.samplePre h u v := by
  change (readOutputBits (outputBits (Layout.output h u v))).read = _
  rw [readOutputBits_eq, Layout.read_output]

abbrev preimageBytes (b w : ℕ) := 8*Layout.sampleWords b w

theorem preimageBytes_pos (b w : ℕ) : 0 < preimageBytes b w := by
  unfold preimageBytes Layout.sampleWords Layout.perturbWords
  omega

private def title : SigabaNeo.Fixed.Unsigned.Title := ⟨"PreimageSample", by decide⟩

private abbrev inputs (b w : ℕ) :=
  randomPair (keyWidth w) targetWidth (8*preimageBytes b w-1+1)

private def randomPort (b w : ℕ) : SampleTape (inputs b w) b w :=
  (randomTape (keyWidth w) targetWidth (8*preimageBytes b w-1+1)).cast
    (show _ = 8*preimageBytes b w by have := preimageBytes_pos b w; omega)

private def packedNet (b w : ℕ) :
    Word (inputs b w) (sampleWidth ((136+w)*1024)).n :=
  preimageNet b w (randomLeft _ _ _) (randomRight _ _ _) (randomPort b w)

def preimageSample (b w : ℕ) : Subcircuit (PreimageInputs w) (PreimageOutputs w) :=
  randomInputs title (8*preimageBytes b w-1) (sampleWidth ((136+w)*1024))
    (packedNet b w)

theorem preimageSample_coins (b w : ℕ) :
    (preimageSample b w).circuit.coins = 8*preimageBytes b w := by
  exact (SigabaNeo.Fixed.Unsigned.randomInputs_coins title (out := sampleWidth ((136+w)*1024))
    (packedNet b w)).trans (by have := preimageBytes_pos b w; omega)

private def raw (b : ℕ) (x : Env (PreimageInputs w))
    (r : BitVec (preimageSample b w).circuit.coins) : (inputs b w).Input :=
  ((x.get .here).data, (x.get (.prev .here)).data, r.extractLsb' 0 (8*preimageBytes b w-1+1))

private theorem exactWidth {m n d : ℕ} (x : BitVec m) (h : d = n) (hc : m = n) :
    (x.extractLsb' 0 d).cast h = x.cast hc := by
  rw [BitVec.extractLsb'_eq_cast (h.trans hc.symm), BitVec.cast_cast]

private theorem raw_tape (b : ℕ) (x : Env (PreimageInputs w))
    (r : BitVec (preimageSample b w).circuit.coins) :
    (randomPort b w).bits (raw b x r) = r.cast (preimageSample_coins b w) := by
  rw [randomPort, Word.bits_cast]
  exact exactWidth r (d := 8*preimageBytes b w-1+1)
    (by have := preimageBytes_pos b w; unfold preimageBytes at *; omega)
    (preimageSample_coins b w)

private theorem run_raw (b : ℕ) (x : Env (PreimageInputs w))
    (r : BitVec (preimageSample b w).circuit.coins) :
    (preimageSample b w).circuit.run x r =
      replyBits w ((packedNet b w).bits (raw b x r)) :=
  SigabaNeo.Fixed.Unsigned.randomInputs_run title (out := sampleWidth ((136+w)*1024))
    (packedNet b w) x r

private theorem raw_key (b : ℕ) (k : Option (Public w × Secret w)) (u : Target)
    (r : BitVec (preimageSample b w).circuit.coins) :
    (randomLeft (keyWidth w) targetWidth (8*preimageBytes b w-1+1)).bits
      (raw b (preimageInput k u) r) = keyBits k := rfl

private theorem raw_target (b : ℕ) (k : Option (Public w × Secret w)) (u : Target)
    (r : BitVec (preimageSample b w).circuit.coins) :
    (randomRight (keyWidth w) targetWidth (8*preimageBytes b w-1+1)).bits
      (raw b (preimageInput k u) r) = coefficients u := rfl

theorem preimageSample_correct (h : Generated b pub t) (u : Target)
    (r : BitVec (preimageSample b w).circuit.coins) :
    preimageOutput (Layout.output h u (tapeBytes (r.cast (preimageSample_coins b w)).toFin)) =
      (preimageSample b w).circuit.run (preimageInput (some (pub,t)) u) r := by
  have he := preimageNet_eq h (raw_key b (some (pub,t)) u r) (raw_target b _ u r) (randomPort b w)
  rw [raw_tape] at he
  exact (congrArg (replyBits w) he.symm).trans (run_raw b _ r).symm

theorem preimageSample_aborted (b w : ℕ) (u : Target)
    (r : BitVec (preimageSample b w).circuit.coins) :
    (preimageSample b w).circuit.run (preimageInput none u) r =
      preimageOutput (Layout.encode (w := w) none) := by
  have he := preimageNet_failed b (raw_key b (w := w) none u r)
    (randomRight _ _ _) (randomPort b w)
  exact (run_raw b _ r).trans (congrArg (replyBits w) he)

end SigabaNeo.Lattices.GPU.Trapdoor
