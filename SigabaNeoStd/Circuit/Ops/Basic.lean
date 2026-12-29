import SigabaNeoStd.Machines.ComponentMachine.Basic
import SigabaNeoStd.Circuit.Ops.Words

/-!
# Common facts for bit-string machines

Bit strings and their chunks (`chunks`, `unchunk`, `natsToBits`) against the tape encoding
(`Component.bitsBE`, `SigabaNeo.Tape.bitsVal`).
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

theorem ofBits_eq_bitsVal (bs : List Bool) : ofBits bs = bitsVal bs := ofBitsBE_eq_bitsVal bs

/-- Width-1 elements are bits. -/
theorem flatMap_bitsBE_one {xs : List ℕ} (h : ∀ x ∈ xs, x < 2) :
    xs.flatMap (Component.bitsBE 1) = natsToBits xs := unchunk_one h

theorem flatMap_bitsToNats (bs : List Bool) : (bitsToNats bs).flatMap (Component.bitsBE 1) = bs :=
  unchunk_one_bitsToNats bs

theorem unchunk_chunks_of_length {n w : ℕ} {bs : List Bool} (h : bs.length = n * w) :
    unchunk w (chunks n w bs) = bs := unchunk_chunks n w bs h

end SigabaNeo.Circuit.Ops
