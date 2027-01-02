import SigabaNeoStd.Lattices.GPU.Runtime.DecomposeStep

namespace SigabaNeo.Lattices.GPU.Runtime.Decompose
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5100000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {d k j z : ℕ}

open Mod64 IntOp
namespace Input

def regular (v : Input) (L : PtxHeapLayout 1 1) (i j k : ℕ) :=
  point 198 ((180,k)::v.inner L i j)
def packed (v : Input) (L : PtxHeapLayout 1 1) (i j k : ℕ) :=
  point 242 ([(216,k),(215,scaled (v.dst i j k) 3),(169,v.result i j k)] ++ v.inner L i j)
def current (v : Input) (L : PtxHeapLayout 1 1) (i j k : ℕ) :=
  if v.compact then v.packed L i j k else v.regular L i j k

def address (v : Input) (param k : ℕ) :=
  plus param (scaled (plus (plus (plus v.retained (low v.s.limbs 3)) 20) (scaled k 1)) 3)

def dstWord (v : Input) (i j k : ℕ) :=
  plus (low (plus k (v.offset i j)) v.s.degree) (v.s.j i)

def compactWord (v : Input) (i j : ℕ) :=
  let a := v.mag i j
  IntOp.choose (neg64 a) a (IntOp.bit (v.minus i j))

def compactAddr (v : Input) (i j k : ℕ) :=
  let b := DoubleWord.minus k (DoubleWord.high i (inverse v.s.degree))
  let a := DoubleWord.minus i (cut i v.s.degree)
  scaled (plus a (low v.s.degree (plus b (v.offset i j)))) 3
end Input

theorem entries (_h : Valid v) (hk : k < v.limbs) :
    v.args[11+v.retained+2*k]? = some (v.p k%B) ∧
    v.args[11+v.retained+(2*k+1)]? = some (inverse (v.p k)) := by
  have eq (n : ℕ) (b : n < 2*v.limbs) :
      v.args[11+v.retained+n]? = some (v.dest n) := by
    rw [Input.args,List.getElem?_append_right (by simp;omega),List.getElem?_ofFn]
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_ofFn,
      show 11+v.retained+n-(11+v.retained) = n by omega,b,dite_true]
  rw [eq _ (by omega),eq _ (by omega)]
  simp only [Input.dest,show 2*k%2 = 0 by omega,show (2*k+1)%2 ≠ 0 by omega,
    show 2*k/2 = k by omega,show (2*k+1)/2 = k by omega,ite_true,ite_false,and_self]

theorem address_eq (v : Input) (param k : ℕ) :
    offset (v.address param k) 0 = offset param (8*(9+3*v.s.limbs+(11+v.retained+2*k))) ∧
    offset (v.address param k) 8 = offset param (8*(9+3*v.s.limbs+(11+v.retained+(2*k+1)))) := by
  constructor <;> simp only [Input.address,offset_eq,plus_eq,scaled_eq (by decide : 1 ≤ 64),
    scaled_eq (by decide : 3 ≤ 64),low_eq,base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
    <;> congr 1 <;> ring

theorem dst_eq (h : Valid v) (hi : i < v.work) (hj : j < v.digits) (hk : k < v.limbs) :
    v.dstWord i j k = v.dst i j k := by
  simp only [Input.dstWord,plus_eq,low_eq,base,Nat.mod_add_mod,Nat.mod_mul_mod]
  rw [Nat.add_comm k]
  exact Nat.mod_eq_of_lt ((h.dst hi hj hk).trans h.bound)

theorem compactAddr_eq (h : Valid v) (hi : i < v.work) (j k : ℕ) :
    v.compactAddr i j k = scaled (v.dst i j k) 3 := by
  have b : i < B := hi.trans (h.limit.trans (by decide))
  have eq : v.s.j i = modWord i v.s.degree (inverse v.s.degree) :=
    (mod_eq b h.shape.degree h.shape.small.2.2.1).symm
  rw [Input.compactAddr,Input.dst,eq]
  apply Mod64.eq (by rw [scaled_eq (by decide)];exact Nat.mod_lt _ (by decide))
    (by rw [scaled_eq (by decide)];exact Nat.mod_lt _ (by decide))
  simp only [modWord,cut,Reduction.residual,cast_shift _ (by decide : 3 ≤ 64),cast_minus,cast_plus,
    cast_low,Nat.cast_add,Nat.cast_mul]
  ring

theorem incr (v : Input) (i j k : ℕ) :
    plus (scaled (v.dst i j k) 3) (scaled v.s.degree 3) = scaled (v.dst i j (k+1)) 3 := by
  simp only [plus_eq,scaled_eq (by decide : 3 ≤ 64),base,Nat.mod_add_mod,Nat.add_mod_mod,Input.dst]
  congr 1;ring

theorem compact_eq (h : Valid v) (c : v.compact = true) (i j k : ℕ) :
    v.compactWord i j = v.result i j k := by
  have m := h.mag i j
  simp only [Input.compactWord,choose_eq,Input.result,Input.p,c,ite_true,Nat.mod_eq_of_lt m]
  split
  · by_cases z : v.mag i j = 0
    · rw [z];rfl
    rw [neg64_eq m (by omega),Nat.mod_eq_of_lt (by omega)]
  · rfl

def regularWord (v : Input) (i j k : ℕ) :=
  let a := modWord (v.mag i j) (v.p k%B) (inverse (v.p k))
  IntOp.choose (negWord a (v.p k%B)) a (bit (v.minus i j))

theorem regular_eq (h : Valid v) (i j : ℕ) (hk : k < v.limbs) :
    regularWord v i j k = v.result i j k := by
  have b := h.p hk
  rw [regularWord,← upper,reduce_eq (h.mag i j) b.1 b.2,neg_eq (Nat.mod_lt _ b.1) b.2,choose_eq]
  rfl

theorem value_eq (h : Valid v) (i : ℕ) (hj : j < v.digits) (lo : v.first i ≤ k)
    (hi : k < v.stop i) : v.value (v.dst i j k) = v.result i j k := by
  obtain ⟨_,d,_,l,_⟩ := h.unpackOut i hj (hi.trans_le (h.range i).2)
  rw [Input.value,h.recover i hj lo hi,d,l]

end SigabaNeo.Lattices.GPU.Runtime.Decompose
