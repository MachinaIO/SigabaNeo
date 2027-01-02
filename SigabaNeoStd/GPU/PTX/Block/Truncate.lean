import SigabaNeoStd.GPU.PTX.Block.PairStore

/-! # A store uses the low bytes of its operand -/

namespace PtxSym.Block.Word
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

theorem At.storeLow {M : Mem} {k b a w v : ℕ} {e : Env Reg Loc} {sp : Win}
    (h : At M k b w (v%2^(8*w))) (loc : e.elems sp w 1 a = some [heapBytes k b w]) :
    Store e M sp w a v (bytes k b w) :=
  Store.of_map (f:=fun j => .heap k (b+j)) loc
    (fun _ _ eq => Nat.add_left_cancel (Loc.heap.inj eq).2) (fun _ => Iff.rfl) h.2

end PtxSym.Block.Word
