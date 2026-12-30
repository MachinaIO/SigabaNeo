import SigabaNeoStd.GPU.PTX.Block.Eval
import SigabaNeoStd.Lattices.GPU.Run.Switching.Cells

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! The inserted bit selects the second arm of a radix-two butterfly.
All shared addresses and local twiddle indices depend only on a lane
and the unrolled pair number. The closed checks below range over all
256 lanes, with reduction by the Lean kernel. -/

namespace Line

def number (j r : ℕ) := if r = 0 then u j else low32 (u j+u (256*r))

def row (j r : ℕ) := shrw 32 (number j r) 6
def high (j r : ℕ) := shl32 (row j r) 7
def lo (j : ℕ) := low32 (u j &&& 63)

def within (b : Pass) (j : ℕ) :=
  if b = .s1 then low32 (shl32 (u j) 1 &&& 126)
  else insert32 (shrw 32 (lo j) (u (12-b.shift))) (low32 (u j &&& u (b.half-1)))
    (13-b.shift) (19+b.shift)

def index (b : Pass) (j r : ℕ) :=
  if b = .s7 then insert32 (row j r) (lo j) 7 25
  else low32 (within b j ||| high j r)

def ptr (b : Pass) (j r : ℕ) := low32 (1024 + shl32 (index b j r) 3)

def root (b : Pass) (j : ℕ) :=
  low32 (shl32 (u j) (u b.shift) &&& u (4096-2^b.shift))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 12000000 in
theorem addr (b : Pass) (hb : b.tile = .line) (r : Fin 4) (j : Fin 256) :
    (low32 (ptr b j r)).toNat = addressOf b.tile (b.place (j.val+256*r.val) 0) ∧
    (low32 (off (ptr b j r) (8*b.half))).toNat = addressOf b.tile (b.place (j.val+256*r.val) 1) ∧
    root b j = u (b.root 0 (j.val+256*r.val)) := by
  revert r j
  cases b <;> cases hb <;> decide +kernel

end Line

end SigabaNeo.Lattices.GPU.Switching
