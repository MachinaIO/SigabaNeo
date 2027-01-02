import SigabaNeoStd.Lattices.GPU.Runtime.GaussianSpec

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

/-! Normalization of the dyadic input parameters. -/
open IntOp
def leading (n : ℕ) := AluOp.apply (.clz 64) [n]
def ext (n : ℕ) := AluOp.apply (.cvt 64 32 false) [n]
theorem ext_eq (l : n < 2^32) : ext n = n := extend_eq l
theorem leading_eq (b : n < B) : leading n = 64-length n := by
  rw [length];split
  · rename_i z;rw [z];rfl
  · rename_i nz
    rw [leading,IntOp.leading (Nat.pos_of_ne_zero nz) b];omega

theorem leadWords (b : n < B) :
    ext (leading n) = 64-length n ∧ ext (sub32 64 (leading n)) = length n := by
  have := length_lt b
  rw [leading_eq b,ext_eq (by omega),sub32_eq (by decide) (by omega),ext_eq (by omega)]
  omega

def dbl (r : Pair) : Pair := (scaled r.1 1,join (scaled r.2 1) (shr r.1 63))

theorem dbl_eq (b : x < 2^127) : dbl (limbs x) = limbs (2*x) := by
  have u : x%B/2^63 < 2^1 := by omega
  have a := lo_lt x
  rw [dbl,shr_eq a (by decide)]
  change (scaled (x%B) 1,join (scaled (x/B) 1) (x%B/2^63)) = _
  rw [scaled_eq (by decide),join_eq _ u (by decide),pow_one]
  simp only [limbs,base,Prod.mk.injEq]
  omega

theorem denom_eq (h : Valid v) :
    dbl (mul v.numerator v.numerator) = limbs v.denom := by
  have r : v.numerator < B := by have := h.numerator;omega
  have b : v.numerator*v.numerator < 2^127 :=
    (Nat.mul_le_mul h.numerator h.numerator).trans_lt (by decide)
  rw [mul_eq r r,dbl_eq b,Input.denom,mul_assoc]

theorem scalar32 (d : Device v.call P L code) (t : v.call.Id) (r : Accesses P.init M R)
    (arg : v.args[j]? = some x) (lim : x < 2^32) :
    Load (P.env t) R M (.sp .global) 4 (argAddr L.paramsAddr v.s.limbs j) x := by
  obtain ⟨b,e⟩ := v.s.has_arg arg
  change 9+3*v.s.limbs+j < v.call.params.length at b
  have u := r.get ((d.io t).view.scalar32 _ b)
  have l := (d.io t).ok.params_bounds.2.1
  rw [off_eq,Arena.address (by omega)] at u
  rw [argAddr_eq,offset_eq,Nat.mod_eq_of_lt (by omega)]
  refine equals u ?_
  change (UInt64.ofNat (((v.s.params v.args)[9+3*v.s.limbs+j]'b).toNat % 2^32)).toNat = _
  rw [e,Nat.mod_eq_of_lt (show x < B by omega),Nat.mod_eq_of_lt lim,toNat_ofNat_lt (by omega)]

theorem size_eq (h : Valid v) :
    low (low v.s.cols v.s.rows) v.s.degree = v.call.work := Sample.Format.size_eq (p:=v.fmt) h.shape

namespace Input
def regs (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) : Bindings :=
  [(23,i),(28,v.fmt.work),(34,64-length v.bound),(37,length v.bound),
   (43,(limbs v.denom).2),(44,(limbs v.denom).1),(46,v.scale),(1,256),(3,v.call.blocks),
   (8,L.paramsAddr),(9,v.s.limbs),(11,plus L.paramsAddr (low v.s.limbs 24)),
   (12,v.precision),(13,v.scale),(14,v.bound),(15,v.center%B),(16,v.words),
   (17,v.attempts),(27,v.s.degree),(30,inverse v.s.degree),(31,v.compact.toNat),
   (32,v.s.width),(45,L.coinsAddr),(47,L.statusAddr),(48,L.outViewsDescAddr)]

def cycle (v : Input) (L : PtxHeapLayout 0 1) : Cycle :=
  ⟨142,995,994,635,v.regs L⟩

end Input

theorem advanceIndex (v : Input) (i : ℕ) :
    plus i (IntOp.wide v.call.blocks 256) = plus i v.call.step := by
  have := v.call.blocks_lt
  rw [IntOp.wide_eq (by omega) (by decide)]
  rfl

theorem endGuard (v : Input) (i : ℕ) :
    ltU 64 (plus i (IntOp.wide v.call.blocks 256)) v.fmt.work =
      ltU 64 (plus i v.call.step) v.fmt.work := by rw [advanceIndex]

theorem valid (v : Input) (L : PtxHeapLayout 0 1) :
    (v.cycle L).Valid v.call code := ⟨rfl,rfl,.inl rfl,fun _ => kept% 25⟩

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
