import SigabaNeoStd.Lattices.GPU.Run.Switching.Column
import SigabaNeoStd.Lattices.GPU.Run.Switching.LineIO

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! The scatter/gather transpose uses 33 shared words per row but 128
global words per row. The two neighboring phases use different bfi
widths to assemble the same seven low bits of the global address. -/

namespace Column

def base (c j : ℕ) (wide : Bool) :=
  insert32 (low32 (u c &&& 3)) (lo j) 5 (if wide then 27 else 2)

def bitsAt (b : UInt64) (j r : ℕ) := low32 (insert32 (row j r) b 7 25)

def packed (c j r : ℕ) := bitsAt (base c j false) j r

def shared (j r : ℕ) := low32 (1024 + shl32 (low32 (row j r*33+lo j)) 3)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
private theorem baseFin (c : Fin 4) (j : Fin 256) (w : Bool) :
    insert32 (u c) (lo j) 5 (if w then 27 else 2) = col c j := by
  revert c j w;decide +kernel

theorem base_eq (c : ℕ) (j : Fin 256) (w : Bool) :
    base c j w = col c j := by
  rw [base,quadIdx,baseFin ⟨c%4,by omega⟩ j w]
  simp [col]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 26000000 in
private theorem positions (c : Fin 4) (j : Fin 256) (r : Fin 8) :
    bitsAt (col c j) j r = u (Tile.column.pos c (pid j r)) ∧
    low32 (low32 (col c j + high j r)) = u (Tile.column.pos c (pid j r)) ∧
    low32 (low32 (col c j ||| high j r)) = u (Tile.column.pos c (pid j r)) := by
  revert c j r;decide +kernel

theorem pos_eq (c : ℕ) (j : Fin 256) (r : Fin 8) :
    packed c j r = u (Tile.column.pos c (pid j r)) ∧
    low32 (low32 (col c j + high j r)) = u (Tile.column.pos c (pid j r)) ∧
    low32 (low32 (col c j ||| high j r)) = u (Tile.column.pos c (pid j r)) := by
  rw [packed,base_eq c j false]
  simpa only [col,Tile.pos,Nat.mod_mod] using positions ⟨c%4,by omega⟩ j r

set_option maxRecDepth 65000 in
set_option maxHeartbeats 5000000 in
theorem shared_eq (j : Fin 256) (r : Fin 8) :
    shared j r = u (addressOf .column (pid j r)) := by
  revert j r; decide +kernel

theorem shared_low (j : Fin 256) (r : Fin 8) :
    (low32 (u (addressOf .column (pid j r)))).toNat = addressOf .column (pid j r) := by
  have := Tile.column.slot_lt (pid8_lt j r.isLt)
  unfold addressOf
  rw [low32_ofNat (by omega),toNat_ofNat_lt (by omega)]

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid}

def polynomial (m : Mode) (c : ℕ) :=
  match m with
  | .up _ => shl64 (u (c/4)) 13
  | .down _ => wide (shrw 32 (u c) 2) 8192

def location (L : Layout m) (c j r : ℕ) :=
  u L.scratchAddr + shl64 (polynomial m c + packed c j r) 3

theorem location_eq (L : Layout m) (t : GridId p) (r : Fin 8) :
    location L t.1 t.2 r = address (u L.scratchAddr) (Tile.column.word t.1 (pid t.2 r)) := by
  have g := p.grid32 t.1
  have first : polynomial m t.1 = u (8192*(t.1.val/4)) := by
    cases m
    · exact shift8192 (by omega)
    · rw [polynomial,quarter g,show (8192:UInt64) = u 8192 by rfl,
        wide_eq (by omega) (by decide),Nat.mul_comm]
  have := Tile.column.pos_lt t.1 (pid8_lt t.2 r.isLt)
  rw [location,first,(pos_eq t.1 t.2 r).1,← UInt64.ofNat_add,shift8 (by omega)]
  rfl

theorem output_eq (L : Layout m) (t : GridId p) (r : Fin 8) :
    u (L.outAddrs 0) + shl64 (wide (u (t.1.val/4)) 8192 +
      u (Tile.column.pos t.1 (pid t.2 r))) 3 =
    address (u (L.outAddrs 0)) (Tile.column.word t.1 (pid t.2 r)) := by
  have := p.grid32 t.1
  have := Tile.column.pos_lt t.1 (pid8_lt t.2 r.isLt)
  rw [show (8192:UInt64) = u 8192 by rfl,wide_eq (by omega) (by decide),
    Nat.mul_comm (t.1.val/4),← UInt64.ofNat_add,shift8 (by omega)]
  rfl

def weight (L : Layout m) (j k : ℕ) :=
  u (L.inAddrs m.tab) + shl64 (u k + u (49168*j)) 3

theorem weight_eq {j k : ℕ} (L : Layout m) (hj : j < 2^30) (hk : k < 8192) (i : ℕ) :
    off (weight L j k) (8*i) = address (u (L.inAddrs m.tab)) (49168*j+(i+k)) := by
  rw [weight,← UInt64.ofNat_add,shift8 (by omega),off_eq,
    UInt64.add_assoc,← UInt64.ofNat_add,address]
  congr 2;omega

end Column

end SigabaNeo.Lattices.GPU.Switching
