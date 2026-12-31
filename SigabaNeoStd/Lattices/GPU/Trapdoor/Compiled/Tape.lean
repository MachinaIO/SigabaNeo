import SigabaNeoStd.Lattices.GPU.Trapdoor.Layout

/-!
# Tape words of a compiled sampler

The kernel reads fixed windows of the same little-endian words that
supply the subcircuit. Only addresses within the input allocation are read.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open SigabaNeo.Lattices.Trapdoor.MP12.Stream

abbrev Tape := ℕ → Word64

def Tape.window (f : Tape) (i k : ℕ) : Words64 k := fun j => f (i+j.val)

def inputWords (v : ByteArray) : Tape :=
  fun i => ⟨(PtxSym.wordAt v i).toNat,UInt64.toNat_lt _⟩

theorem inputWords_window (n : ℕ) (v : ByteArray) :
    (inputWords v).window 0 n = Layout.words n v := by
  funext j
  simp [Tape.window,inputWords,Layout.words]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
