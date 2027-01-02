import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetGate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetSequence

/-! # Initial residual, power, radius and ballot mask of a positional sample -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape DoubleWord

set_option maxRecDepth 45000
set_option maxHeartbeats 6600000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

def initial (p : Plan) (k x y : ℕ) : Stage p :=
  ⟨k,0,Transform.subMod64 x y p.prime,0,p.s.base*p.s.power p.md%p.prime⟩

theorem Valid.stage (h : p.Valid) (hk : k < p.s.n)
    (x y : ℕ) : (p.initial k x y).Valid := by
  have hp : 0 < p.prime := (by decide : 0 < 3).trans_le h.prime.1
  exact ⟨h,hk,h.digits.1,Ntt.sub64_lt x y p.prime,show 0 < 2^128 by decide,
    (Nat.mod_lt _ hp).trans h.prime.2⟩

theorem Valid.firstValues (h : p.Valid) (k x y : ℕ) :
    p.s.power p.md = (p.initial k x y).weight ∧ p.s.norm p.md = (p.initial k x y).norm := by
  have d : (p.initial k x y).depth = p.length-1 := by
    change min _ (p.digits-0) = _
    exact min_eq_left (by have := h.count;omega)
  rw [Stage.weight,Stage.norm,d,Shape.norm_eq,Nat.sub_add_cancel h.count.1]
  exact ⟨rfl,rfl⟩

theorem Valid.scale (h : p.Valid) (k x y : ℕ) :
    Reciprocal.multiply (limbs p.md.mu) p.prime (extend p.s.base) (p.s.power p.md) =
      (p.initial k x y).scale := by
  rw [extend_eq h.shape.base.2]
  exact Reciprocal.multiply_eq (h.shape.base.2.trans (by decide : 2^32 < 2^64))
    ((h.shape.power_lt h.member).trans h.prime.2)
    ((by decide : 0 < 3).trans_le h.prime.1) h.prime.2

theorem Valid.radius (h : p.Valid) :
    AluOp.apply (.shl 64) [p.s.g,6] = p.radius := by
  change (p.s.g <<< 6)%2^64 = _
  rw [Nat.shiftLeft_eq,Nat.mul_comm]
  exact Nat.mod_eq_of_lt (h.radius_lt.trans (by decide))

theorem Valid.negative (h : p.Valid) :
    AluOp.apply (.neg 64) [AluOp.apply (.shl 64) [p.s.g,6]] = (2^64-p.radius)%2^64 := by
  rw [h.radius]
  have := h.radius_lt
  change ofInt 64 (-↑p.radius) = _
  unfold ofInt
  omega

def inOctet (k i : ℕ) := AluOp.apply (.and 32) [k%8*8+i,7]
def groupBit (k i : ℕ) := AluOp.apply (.sub 32)
  [AluOp.apply (.and 32) [k%8*8+i,31],inOctet k i]

theorem inOctet_eq (k : ℕ) (hi : i < 8) : inOctet k i = i := by
  change ((k%8*8+i) &&& (2^3-1))%2^32 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem groupBit_eq (k : ℕ) (hi : i < 8) : groupBit k i = position k := by
  have l : AluOp.apply (.and 32) [k%8*8+i,31] = position k+i := by
    change ((k%8*8+i) &&& (2^5-1))%2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    unfold position octet
    dsimp;omega
  have := position_le k
  rw [groupBit,l,inOctet_eq k hi,wrap_sub _ _ (by omega)]
  omega

theorem initialMask (k : ℕ) (hi : i < 8) :
    AluOp.apply (.shl 32) [255,groupBit k i] = mask k := by
  have := position_le k
  rw [groupBit_eq k hi]
  change (255 <<< Nat.min (position k%2^32) 32)%2^32 = _
  have e : Nat.min (position k%2^32) 32 = position k := by
    change min _ _ = _
    rw [Nat.mod_eq_of_lt (by omega),min_eq_left (by omega)]
  rw [e,Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (mask_lt k)

theorem step_eq (h : p.Valid) : AluOp.apply (.shl 64) [p.s.n,3] = 8*p.s.n := by
  change (p.s.n <<< 3)%2^64 = _
  have := h.shape.n_le
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  omega

theorem half_eq (h : p.Valid) : AluOp.apply (.shr 64 false) [p.s.g,1] = p.s.g/2 := by
  have := h.shape.g_bound
  change (p.s.g%2^64) >>> 1 = _
  rw [Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]

theorem loadAP (f : Source p heap tape M) (u : p.Id) (hk : k < p.s.n)
    (val : Word.At M 3 (p.s.ap+8*p.slot k) 8 y) :
    Load ((p.prog heap).env u) p.common M .generic 8 (IntOp.disp (p.apAddr k)) y := by
  have hi := f.valid.slot_lt hk
  have lt := f.regions.ap.lt f.placed (by decide) hi
  rw [apAddr,disp_eq lt]
  refine val.load (f.regions.ap.generic f.placed f.adm ordinary rfl u.1 u.2 (by decide) hi) ?_
  rintro l ⟨j,hj,rfl⟩
  have bound : 8*p.s.coords+8*(p.s.count*p.s.n) ≤ p.s.v := by unfold Shape.v;omega
  exact .inr (.inl ⟨p.s.ap+8*p.slot k+j,by unfold drawBytes drawStatus ap;omega,by rw [Nat.zero_add]⟩)

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
