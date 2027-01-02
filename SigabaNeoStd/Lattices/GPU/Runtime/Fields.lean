import SigabaNeoStd.Lattices.GPU.Runtime.Coordinates

namespace SigabaNeo.Lattices.GPU.Runtime.Regs
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

/-! The PTX forms of addresses in the shape, modulus and per-call tables. -/
open DoubleWord Reduction
local notation "B" => (2^64 : ℕ)
variable {a : ℕ} {p : Invocation a} {s : Shape} {args : List ℕ}
  {e : Env Reg Loc} {L : PtxHeapLayout a 1} {M : Mem} {R : Loc → Prop}
  {j x k i : ℕ}

def argScaled (param limbs j : ℕ) :=
  offset (plus param (scaled (low limbs 3) 3)) (72+8*j)

def argOffset (param limbs j : ℕ) :=
  offset (plus (plus param (scaled (low limbs 3) 3)) 72) (8*j)

theorem argScaled_eq (param limbs j : ℕ) :
    argScaled param limbs j = offset param (8*(9+3*limbs+j)) := by
  simp only [argScaled,offset_eq,plus_eq,scaled_eq (by decide : 3 ≤ 64),low_eq,base,
    Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  congr 1;ring

theorem argOffset_eq (param limbs j : ℕ) :
    argOffset param limbs j = offset param (8*(9+3*limbs+j)) := by
  simp only [argOffset,offset_eq,plus_eq,scaled_eq (by decide : 3 ≤ 64),low_eq,base,
    Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  congr 1;ring

def limbRaw (s : Shape) (i : ℕ) :=
  modWord (divWord i s.degree (inverse s.degree)) s.limbs (inverse s.limbs)

namespace Source

variable (u : Source p L e M R)
include u

theorem byScale (eq : p.params = s.params args) (v : args[j]? = some x) (lim : x < B) :
    Load e R M (.sp .global) 8 (argScaled L.paramsAddr s.limbs j) x :=
  move (u.arg eq v lim) (argScaled_eq ..)

theorem byOffset (eq : p.params = s.params args) (v : args[j]? = some x) (lim : x < B) :
    Load e R M (.sp .global) 8 (argOffset L.paramsAddr s.limbs j) x :=
  move (u.arg eq v lim) (argOffset_eq ..)

theorem field (eq : p.params = s.params args) (bound : j < s.limbs) (which : k = j) :
    Load e R M (.sp .global) 8 (qAddr L.paramsAddr k) (s.modulus j%B) :=
  move (u.scalar eq (s.has_q args bound)) ((qAddr_eq _ k).trans (by rw [which]))

theorem mu (eq : p.params = s.params args) (bound : j < s.limbs) (which : k = j) :
    Load e R M (.sp .global) 8 (inverseAddr L.paramsAddr s.limbs k)
      (Barrett.reciprocal (s.modulus j)/B) :=
  move (u.scalar eq (s.has_hi args bound))
    ((inverseAddr_eq _ _ k).trans (by rw [which]))

theorem modulus (eq : p.params = s.params args) (h : s.Valid) (hi : i < B) :
    Load e R M (.sp .global) 8 (qAddr L.paramsAddr (limbRaw s i)) (s.q i%B) :=
  u.field eq (h.limb i) (Regs.limb h hi)

theorem reciprocal (eq : p.params = s.params args) (h : s.Valid) (hi : i < B) :
    Load e R M (.sp .global) 8 (inverseAddr L.paramsAddr s.limbs (limbRaw s i))
      (Barrett.reciprocal (s.q i)/B) :=
  u.mu eq (h.limb i) (Regs.limb h hi)

end Source
end SigabaNeo.Lattices.GPU.Runtime.Regs
