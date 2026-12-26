import SigabaNeoStd.Machines.IRMachine.Basic
import SigabaNeoStd.Graph.Ops.Words

/-!
# Common facts for bit-string machines

Bit strings and their chunks (`chunks`, `unchunk`, `natsToBits`) against the tape encoding
(`IR.bitsBE`, `SigabaNeo.Tape.bitsVal`).
-/

namespace SigabaNeo.Graph.Ops

open SigabaNeo.Graph SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.IRMachines

theorem ofBits_eq_bitsVal (bs : List Bool) : ofBits bs = bitsVal bs := ofBitsBE_eq_bitsVal bs

/-- Width-1 elements are bits. -/
theorem flatMap_bitsBE_one {xs : List ℕ} (h : ∀ x ∈ xs, x < 2) :
    xs.flatMap (IR.bitsBE 1) = natsToBits xs := unchunk_one h

theorem flatMap_bitsToNats (bs : List Bool) : (bitsToNats bs).flatMap (IR.bitsBE 1) = bs :=
  unchunk_one_bitsToNats bs

theorem unchunk_chunks_of_length {n w : ℕ} {bs : List Bool} (h : bs.length = n * w) :
    unchunk w (chunks n w bs) = bs := unchunk_chunks n w bs h

end SigabaNeo.Graph.Ops
