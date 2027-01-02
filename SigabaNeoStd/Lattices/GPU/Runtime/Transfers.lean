import SigabaNeoStd.Lattices.GPU.Runtime.BitOps

namespace SigabaNeo.Lattices.GPU.Runtime.Regs
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-! Generic PTX loads and both words of the limb-indexed reciprocal. -/
open DoubleWord Reduction
local notation "B" => (2^64 : ℕ)
variable {a : ℕ} {p : Invocation a} {s : Shape} {args : List ℕ}
  {e : Env Reg Loc} {L : PtxHeapLayout a 1} {M : Mem} {R : Loc → Prop}
  {j x k i : ℕ}

def pairAddr (param limbs k : ℕ) :=
  plus param (scaled (plus (scaled k 1) limbs) 3)

theorem pairAddr_eq (param limbs k : ℕ) :
    offset (pairAddr param limbs k) 72 = offset param (8*(9+limbs+2*k)) ∧
    offset (pairAddr param limbs k) 80 = offset param (8*(9+limbs+(2*k+1))) := by
  constructor <;> simp only [pairAddr,offset_eq,plus_eq,scaled_eq (by decide : 1 ≤ 64),
    scaled_eq (by decide : 3 ≤ 64),base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod] <;>
    congr 1 <;> ring

theorem shifted (ptr i : ℕ) :
    offset (plus ptr (scaled i 3)) 0 = IntOp.ptr ptr i 3 := by
  rw [IntOp.ptr,IntOp.disp,add_zero,IntOp.asNat,Nat.mod_mod,Nat.shiftLeft_eq,offset_eq,
    plus_eq,scaled_eq (by decide),Nat.add_zero,Nat.mod_mod]

theorem ptr_eq (ptr i j : ℕ) : IntOp.ptr ptr i j = (ptr+i*2^j)%B := by
  rw [IntOp.ptr,IntOp.disp,add_zero,IntOp.asNat,Nat.mod_mod,Nat.shiftLeft_eq,Nat.add_mod_mod]

theorem prev (ptr i : ℕ) : plus (plus ptr (scaled (i+1) 3)) (B-8) = plus ptr (scaled i 3) := by
  simp only [plus_eq,scaled_eq (by decide : 3 ≤ 64),base,Nat.mod_add_mod,Nat.add_mod_mod]
  omega

namespace Source

variable (u : Source p L e M R)
include u

theorem viaTail (eq : p.params = s.params args) (v : args[j]? = some x) (lim : x < B) :
    Load e R M (.sp .global) 8 (offset (tailAddr L.paramsAddr s.limbs) (8*j)) x :=
  move (u.fixed eq v lim) (tailAddr_eq ..)

theorem pair (eq : p.params = s.params args) (bound : j < s.limbs) (which : k = j) :
    let ptr := pairAddr L.paramsAddr s.limbs k
    Load e R M (.sp .global) 8 (offset ptr 72) (Barrett.reciprocal (s.modulus j)%B) ∧
    Load e R M (.sp .global) 8 (offset ptr 80) (Barrett.reciprocal (s.modulus j)/B) := by
  subst k
  exact ⟨move (u.scalar eq (s.has_lo args bound)) (pairAddr_eq ..).1,
    move (u.scalar eq (s.has_hi args bound)) (pairAddr_eq ..).2⟩

theorem genericAt (k : Fin a) {v : Buffer} (b : p.inputs k = v)
    (hi : i < v.count) (hw : v.width = 2^j) (small : j ≤ 3) :
    Load e R M .generic (2^j) (IntOp.ptr (L.inAddrs k) i j) (v.get i) := by
  have q := u.readAt k b hi hw small
  obtain ⟨A,d,r⟩ := u.ready
  obtain ⟨low,lim,_⟩ := d.ok.in_bounds k
  rw [b,Buffer.size_encode,Buffer.size,hw] at lim
  have mul := Nat.mul_le_mul_left (2^j) hi.le
  have good : ptxHeapBase ≤ IntOp.ptr (L.inAddrs k) i j := by
    rw [Regs.ptr_eq,Nat.mul_comm i,Nat.mod_eq_of_lt (by omega)]
    exact low.trans (Nat.le_add_right ..)
  unfold Load
  rw [d.unified _ good]
  exact q

end Source
end SigabaNeo.Lattices.GPU.Runtime.Regs
