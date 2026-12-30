import SigabaNeoStd.Lattices.GPU.Run.Switching.Route

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! Address arithmetic at the boundary between a tiled transform and
its global buffers. A block number encodes a polynomial and two bits
selecting one of the four 2048-word tiles. -/

variable {i j c k r : ℕ}

theorem wide_eq (hi : i < 2^32) (hj : j < 2^32) :
    wide (u i) (u j) = u (i*j) := by
  rw [wide,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

theorem shift8 (hi : i < 2^60) : shl64 (u i) 3 = u (8*i) := shl64_ofNat hi

theorem shift8192 (hi : i < 2^50) : shl64 (u i) 13 = u (8192*i) := by
  rw [shl64,toNat_ofNat_lt (by omega),show Nat.min ((13:UInt64).toNat % 2^32) 64 = 13 by decide,
    Nat.shiftLeft_eq,show i*2^13 = 8192*i by omega,Nat.mod_eq_of_lt (by omega)]

theorem shift4 (hi : i < 2^30) : shl32 (u i) 2 = u (4*i) := by
  rw [shl32,toNat_ofNat_lt (by omega),Nat.shiftLeft_eq]
  change u (i*4%2^32) = _
  rw [Nat.mod_eq_of_lt (by omega),Nat.mul_comm]

theorem quarter (hc : c < 2^32) : shrw 32 (u c) 2 = u (c/4) := by
  rw [shrw,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hc,
    show Nat.min ((2:UInt64).toNat % 2^32) 32 = 2 by decide,Nat.shiftRight_eq_div_pow]

theorem quadIdx (c : ℕ) : low32 (u c &&& 3) = u (c%4) := by
  rw [show (3:UInt64) = u (2^2-1) by rfl,← UInt64.ofNat_and,
    Nat.and_two_pow_sub_one_eq_mod,low32_ofNat (by omega)]

theorem and32 (i : ℕ) : u i &&& 4294967295 = u (i%2^32) := by
  rw [show (4294967295:UInt64) = u (2^32-1) by rfl,← UInt64.ofNat_and,
    Nat.and_two_pow_sub_one_eq_mod]

def partOffset (c : ℕ) := low32 (low32 (shl32 (u c) 11 &&& 6144))

theorem part_eq (hc : c < 2^32) : partOffset c = u (2048*(c%4)) := by
  rw [partOffset,shl32,toNat_ofNat_lt (by omega),
    show Nat.min ((11:UInt64).toNat % 2^32) 32 = 11 by decide,
    show (6144:UInt64) = u (((2^2-1) <<< 11) % 2^32) by rfl,
    ← UInt64.ofNat_and,← Nat.and_mod_two_pow,← Nat.shiftLeft_and_distrib,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq,
    show (c%2^2)*2^11 = 2048*(c%4) by omega,Nat.mod_eq_of_lt (by omega),
    low32_ofNat (by omega),low32_ofNat (by omega)]

theorem part_eq' (c : ℕ) :
    low32 (shl32 (low32 (u c &&& 3)) 11) = u (2048*(c%4)) := by
  rw [quadIdx,shl32,toNat_ofNat_lt (by omega),
    show Nat.min ((11:UInt64).toNat % 2^32) 32 = 11 by decide,Nat.shiftLeft_eq,
    show (c%4)*2^11 = 2048*(c%4) by omega,Nat.mod_eq_of_lt (by omega),
    low32_ofNat (by omega)]

theorem combine (i c : ℕ) :
    u (8192*i) ||| u (2048*(c%4)) = u (8192*i+2048*(c%4)) := by
  rw [← UInt64.ofNat_or, Nat.or_comm,show 8192*i = i*2^13 by omega,
    nat_or_mul_two_pow_eq_add (by omega), Nat.add_comm]

theorem index_offset (v : UInt64) (i j : ℕ) :
    off (address v i) (8*j) = address v (i+j) := by
  rw [address,address,off_eq,UInt64.add_assoc,← UInt64.ofNat_add,Nat.mul_add]

theorem line_offset (v : UInt64) (c j r : ℕ) :
    off (address v (Tile.line.word c j)) (2048*r) = address v (Tile.line.word c (pid j r)) := by
  rw [show 2048*r = 8*(256*r) by omega,index_offset,Tile.line_word,Tile.line_word,
    Nat.add_assoc];rfl

theorem line_pos (v : UInt64) (d c j r : ℕ) :
    off (address v (8192*d + Tile.line.pos c j)) (2048*r) =
      address v (8192*d + Tile.line.pos c (pid j r)) := by
  rw [show 2048*r = 8*(256*r) by omega,index_offset]
  simp only [Tile.pos,pid,Nat.add_assoc]

theorem line_start (j : Fin 256) :
    low32 (1024 + shl32 (u j) 3) = u (addressOf .line j) := by
  revert j
  decide +kernel

theorem line_address (j : Fin 256) (r : Fin 8) :
    (low32 (off (u (addressOf .line j)) (2048*r.val))).toNat =
      addressOf .line (pid j r) := by
  rw [off_eq,← UInt64.ofNat_add]
  simp only [addressOf,Tile.slot,pid]
  rw [low32_ofNat (by omega),toNat_ofNat_lt (by omega)]
  omega

theorem line_store (j : Fin 256) (r : Fin 8) :
    (low32 (off (low32 (1024 + shl32 (u j) 3)) (2048*r.val))).toNat =
      addressOf .line (pid j r) := by rw [line_start];exact line_address j r

theorem base_address {d : ℕ} (hd : d < 2^32) (c : ℕ) (j : Fin 256) :
    shl64 ((u (8192*d) ||| u (2048*(c%4))) + low32 (u j)) 3 =
      u (8*(8192*d + Tile.line.pos c j)) := by
  rw [combine,low32_ofNat (by omega),← UInt64.ofNat_add,shift8 (by omega),Nat.add_assoc];rfl

theorem line_base (hc : c < 2^32) (j : Fin 256) :
    shl64 ((wide (shrw 32 (u c) 2) 8192 ||| partOffset c) + low32 (u j)) 3 =
      u (8*(2048*c + j.val)) := by
  rw [quarter hc,show (8192:UInt64) = u 8192 by rfl,wide_eq (by omega) (by decide),
    Nat.mul_comm (c/4),part_eq hc,base_address (by omega)]
  simp only [Tile.pos]
  congr 1;omega

theorem line_word (hc : c < 2^32) (j : Fin 256) :
    shl64 ((wide (shrw 32 (u c) 2) 8192 ||| partOffset c) + low32 (u j)) 3 =
      u (8*Tile.line.word c j) := by
  rw [line_base hc,Tile.line_word,Nat.mul_comm c]

end SigabaNeo.Lattices.GPU.Switching
