import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileGates

/-! # Pass length, stride and scope of the compiled synchronization -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


def inverseBits (r : ℕ) := choose 1 2 (AluOp.apply (.setp .eq 32 true) [r,1])
def forwardBits (r : ℕ) :=
  let u := AluOp.apply (.and 32) [r,1]
  choose (inverseBits r) u (AluOp.apply (.setp .eq 32 true) [u,0])

def prevBit (prev : Bool) :=
  AluOp.apply (.setp .ne 16 true) [AluOp.apply (.and 16) [bit prev,255],0]

def invLocal (b : Plan) (r : ℕ) :=
  both (ltU 32 (gap b true r) 6) (AluOp.apply (.setp .ne 32 true) [r,1])
def fwdLocal (r : ℕ) :=
  both (AluOp.apply (.setp .eq 32 true) [forwardBits r,2])
    (ltU 32 (AluOp.apply (.sub 32) [r,forwardBits r]) 6)

variable {prev : Bool}

theorem invBits_eq (hr : r < 2^32) : inverseBits r = Tile.bits true r := by
  rw [inverseBits,signed_eq hr (by decide),choose_eq]
  simp [Tile.bits]

theorem fwdBits_eq (hr : r < 2^32) : forwardBits r = Tile.bits false r := by
  have e : AluOp.apply (.and 32) [r,1] = r%2 := by
    change (r &&& (2^1-1))%2^32 = r%2
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  dsimp only [forwardBits]
  rw [e,signed_eq (by omega) (by decide),choose_eq,invBits_eq hr]
  simp only [Tile.bits,ite_true,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  split_ifs <;> omega

theorem prevBit_eq (prev : Bool) : prevBit prev = bit prev := by cases prev <;> rfl

theorem invLocal_eq (h : b.Tiled κ) (hr : r < 2^32) :
    invLocal b r = bit (warpLocal b.n.log2 true r) := by
  have le : gap b true r < 2^32 := by
    have := h.high
    simp only [gap,Tile.shift,ite_true]
    omega
  rw [invLocal,ltU_eq le (by decide),signed_ne hr (by decide),both_eq]
  apply congrArg bit
  rw [Bool.eq_iff_iff]
  rw [warpLocal,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,Tile.bits]
  simp only [ite_true,gap]
  split_ifs <;> omega

theorem gap_eq (hr : 0 < r) (lim : r < 2^32) (b : Plan) :
    AluOp.apply (.sub 32) [r,forwardBits r] = gap b false r := by
  rw [fwdBits_eq lim,sub_eq lim (bits_ok false hr).2]
  rfl

theorem fwdLocal_eq (hr : 0 < r) (lim : r < 2^32) (b : Plan) :
    fwdLocal r = bit (warpLocal b.n.log2 false r) := by
  have := bits_ok false hr
  rw [fwdLocal,gap_eq hr lim b,fwdBits_eq lim,signed_eq (by omega) (by decide),
    ltU_eq (by change r-Tile.bits false r < _;omega) (by decide),both_eq]
  apply congrArg bit
  rw [Bool.eq_iff_iff]
  rw [warpLocal,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,gap]

theorem laneTest (h : b.Tiled κ) : ltU 32 b.m 33 = bit (short b) := by
  rw [ltU_eq (by have := h.sizeOf;omega) (by decide)]
  apply congrArg bit
  rw [short,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem fwdGuard (h : b.Tiled κ) (hr : 0 < r) (lim : r < 2^32) (prev : Bool) :
    taken (either (ltU 32 b.m 33) (both (prevBit prev) (fwdLocal r))) =
      usesWarp b false r prev := by
  rw [fwdLocal_eq hr lim b,prevBit_eq,both_eq,laneTest h,either_eq,taken_bit,
    usesWarp,ite_eq_right hr.ne']

theorem invGuard (h : b.Tiled κ) (hr : 0 < r) (lim : r < 2^32) (prev : Bool) :
    taken (either (ltU 32 b.m 33) (both (invLocal b r) (prevBit prev))) =
      usesWarp b true r prev := by
  rw [invLocal_eq h lim,prevBit_eq,both_eq,laneTest h,either_eq,taken_bit,usesWarp,
    ite_eq_right hr.ne',Bool.and_comm]

theorem checkedPrev (p : Bool) : choose 1 0 (bit p) = bit p := by cases p <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
