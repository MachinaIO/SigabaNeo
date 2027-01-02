import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileOffset

/-! # The shift, mask and OR used for the butterfly indices -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


local notation "L" => (2^32 : ℕ)

def shl (x s : ℕ) := AluOp.apply (.shl 32) [x,s]
def shr (x s : ℕ) := AluOp.apply (.shr 32 false) [x,s]
def mask (s : ℕ) := AluOp.apply (.not 32) [shl (L-1) s]
def low (x m : ℕ) := AluOp.apply (.and 32) [x,m]
def indexOp (s a m g : ℕ) := AluOp.apply (.or 32) [shl (shr g s) a,low g m]
def twOp (i m h : ℕ) := shl (low i m) h

variable {x y m a z l : ℕ}

theorem shl_eq (x : ℕ) (hs : s ≤ 32) : shl x s = x*2^s%L := by
  simp only [shl,AluOp.apply,Nat.mod_eq_of_lt (show s < L by omega),
    show Nat.min s 32 = s from min_eq_left hs,Nat.shiftLeft_eq]

theorem shr_eq (hx : x < L) (hs : s ≤ 32) : shr x s = x/2^s := by
  simp only [shr,AluOp.apply,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (show s < L by omega),show Nat.min s 32 = s from min_eq_left hs,
    Nat.shiftRight_eq_div_pow]

theorem mask_eq (hs : s ≤ 32) : mask s = 2^s-1 := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have nz : 0 < (2:ℕ)^s := by positivity
  have shift : ((L-1)*2^s)%L = L-2^s := by
    rw [show (L-1)*2^s = L*(2^s-1)+(L-2^s) by
      rw [Nat.sub_mul,Nat.mul_sub]; omega, Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  rw [mask,shl_eq _ hs,shift]
  simp only [AluOp.apply,Nat.mod_eq_of_lt (show L-2^s < L by omega)]
  omega

theorem low_eq (x : ℕ) (hs : s ≤ 32) : low x (mask s) = x%2^s := by
  rw [low,mask_eq hs]
  change (x &&& (2^s-1))%L = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt
    ((Nat.mod_lt _ (by positivity : 0 < (2:ℕ)^s)).trans_le (Nat.pow_le_pow_right (by decide) hs))]

theorem index_eq (hs : s+j ≤ 32) (hg : g < L) (lt : slot s (2^j) g 0 < L) :
    indexOp s (s+j) (mask s) g = slot s (2^j) g 0 := by
  rw [indexOp,shr_eq hg (by omega),shl_eq _ hs,low_eq _ (by omega)]
  change ((g/2^s*2^(s+j)%L) ||| (g%2^s))%L = _
  have e : g/2^s*2^(s+j) ≤ slot s (2^j) g 0 := by
    rw [slot,pow_add,show g/2^s*(2^s*2^j) = 2^s*(2^j*(g/2^s)+0) by ring]
    exact Nat.le_add_right ..
  rw [Nat.mod_eq_of_lt (e.trans_lt lt),← Nat.shiftLeft_eq,slot_or,Nat.mod_eq_of_lt lt]

theorem twOp_eq (hj : j ≤ l) (hl : l ≤ 32) (lt : twiddle l j i < L)
    (e : x = i) (u : m = mask j) (v : y = l-j) :
    twOp x m y = twiddle l j i := by
  rw [twOp,e,u,v,low_eq _ (by omega),shl_eq _ (by omega)]
  exact Nat.mod_eq_of_lt lt

theorem timesStride (hs : s ≤ 12) (hk : k ≤ 3) : shl k s = k*2^s := by
  have := Nat.mul_le_mul hk (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
  rw [shl_eq _ (by omega),Nat.mod_eq_of_lt (by omega)]

theorem toSlot (h : b.Tiled κ) (hg : g < b.n/2^j) (hs : s+j ≤ b.n.log2) :
    indexOp s (s+j) (mask s) g = slot s (2^j) g 0 := by
  have := h.high
  have le := Nat.div_le_self b.n (2^j)
  exact index_eq (by omega) ((hg.trans_le le).trans h.n32)
    (((groups h.powers hs).inside hg (by positivity : 0 < (2:ℕ)^j)).trans h.n32)

theorem nextSlot (lt : slot s a g k < 8192)
    (base : x = slot s a g 0) (e : y = k*2^s) :
    plus y x = slot s a g k := by
  rw [plus,base,e,Nat.add_comm,← offset,Nat.mod_eq_of_lt (by omega)]

theorem addrNext (lt : slot s a g k < 8192)
    (base : x = addr (slot s a g 0)) (e : y = k*2^s) :
    plus x (scaledOffset y) = addr (slot s a g k) := by
  have le : k*2^s < 8192 := by rw [offset] at lt; omega
  refine plus_eq ?_ (addr_lt lt)
  rw [base,e,scaledOffset_eq le,offset s a g k,addr,addr]
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
