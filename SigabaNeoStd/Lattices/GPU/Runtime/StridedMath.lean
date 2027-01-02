import SigabaNeoStd.Lattices.GPU.Runtime.StridedArgs

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Strided
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4900000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Strided} {P : Machine (v.call (.strided f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.strided f)).Id} {i k j b x : ℕ}

/-! Integer coordinates for the compiler's reassociated pointers. -/
open Mod64

def lbase (f : Strided) (v : Input) (i : ℕ) :=
  let z := residual i v.s.stride (inverse v.s.stride)
  let x := low f.matrix (divWord i v.s.stride (inverse v.s.stride))
  let j := modWord i v.s.degree (inverse v.s.degree)
  plus (plus (minus x j) z) (IntOp.choose 0 (neg64 v.s.stride) (IntOp.ltU 64 z v.s.stride))

def rbase (f : Strided) (v : Input) (i : ℕ) :=
  plus (low f.coeff (modWord i v.s.degree (inverse v.s.degree)))
    (low f.row (divWord i v.s.stride (inverse v.s.stride)))

theorem lbase_eq (h : Valid v (.strided f)) (hi : i < v.s.count) :
    f.lbase v i = f.leftBase v i := by
  have b := h.small hi
  have fit := (left_lt h hi 0).trans h.left
  have rem : v.slot i = remAdd i v.s.stride :=
    (remAdd_eq b h.shape.stride h.shape.small.2.2.2.2.1).symm
  unfold lbase
  rw [mod_eq b h.shape.degree h.shape.small.2.2.1,div_eq b h.shape.stride h.shape.small.2.2.2.2.1]
  apply Mod64.eq (plus_lt ..) (by omega)
  rw [leftBase,Input.start,Nat.cast_add,Nat.cast_sub (Valid.j_le v i),rem]
  simp only [remAdd,cast_plus,cast_minus,cast_low,Nat.cast_mul,Input.poly,Shape.j]
  ring

theorem rbase_eq (h : Valid v (.strided f)) (hi : i < v.s.count) :
    f.rbase v i = f.rightBase v i := by
  have b := h.small hi
  have fit := (right_lt h hi h.terms).trans h.right
  unfold rbase
  rw [mod_eq b h.shape.degree h.shape.small.2.2.1,div_eq b h.shape.stride h.shape.small.2.2.2.2.1]
  apply Mod64.eq (plus_lt ..) (by omega)
  simp only [rightBase,cast_plus,cast_low,Nat.cast_add,Nat.cast_mul,Input.poly,Shape.j]
  ring

def position (v : Input) (i k : ℕ) :=
  let n := v.s.degree
  let x := minus (plus (v.s.j i) n) (modWord k n (inverse n))
  modWord x n (inverse n)

theorem xIndex (h : Valid v (.strided f)) (hi : i < v.s.count) (hk : k < v.terms) :
    plus (f.leftBase v i) (position v i k) = f.leftBase v i + slot v i k := by
  have b := (left_lt h hi k).trans h.left
  have j := h.shape.j i
  have n := h.shape.degree_lt
  have m := Nat.mod_lt k h.shape.degree
  have lim := h.shape.small.2.2.1
  have sub : minus (plus (v.s.j i) v.s.degree) (k%v.s.degree) =
      v.s.j i+v.s.degree-k%v.s.degree := by
    rw [plus_eq,minus_eq _ _ (by unfold base;omega)];unfold base;omega
  rw [position,mod_eq (hk.trans h.limitTerms) h.shape.degree lim,sub,
    mod_eq (by omega) h.shape.degree lim,plus_eq]
  exact Nat.mod_eq_of_lt b

theorem yIndex (h : Valid v (.strided f)) (hi : i < v.s.count) (hk : k < v.terms) :
    plus (f.rightBase v i) k = f.rightBase v i+k :=
  (plus_eq ..).trans (Nat.mod_eq_of_lt ((right_lt h hi hk).trans h.right))

/-- The PTX subtracts one instead of adding one when correcting the
quotient because only its parity is observed. -/
def altDiv (k n : ℕ) := plus (DoubleWord.high k (inverse n))
  (IntOp.choose (B-1) 0 (IntOp.geU 64 (residual k n (inverse n)) n))

theorem parity {k n : ℕ} (hk : k < B) (hn : 0 < n) (lim : n < B) :
    mask (altDiv k n) 1 = k/n%2 := by
  have b := Mod64.minus_lt k (low (DoubleWord.high k (inverse n)) n)
  rw [show mask (altDiv k n) 1 = altDiv k n%2 from mask_eq _ (by decide : 1 ≤ 64),
    ← div_eq hk hn lim,divWord,altDiv,Reduction.residual,IntOp.geU_eq b lim,
    IntOp.choose_eq,IntOp.choose_eq,plus_eq,plus_eq]
  unfold base
  split <;> omega

def polarity (v : Input) (i k : ℕ) :=
  let a := AluOp.apply (.setp .gt 64 false)
    [modWord k v.s.degree (inverse v.s.degree),v.s.j i]
  let b := AluOp.apply (.setp .eq 64 false) [mask (altDiv k v.s.degree) 1,1]
  AluOp.apply (.xor 1) [a,b]

theorem negative_eq (h : Valid v (.strided f)) (i : ℕ) (hk : k < v.terms) :
    IntOp.taken (polarity v i k) = negative v i k := by
  have b := hk.trans h.limitTerms
  have lim := h.shape.small.2.2.1
  rw [polarity,mod_eq b h.shape.degree lim,
    IntOp.gtU_eq ((Nat.mod_lt k h.shape.degree).trans lim) ((h.shape.j i).trans lim),
    parity b h.shape.degree lim,negative]
  have p : k/v.s.degree%2 = 0 ∨ k/v.s.degree%2 = 1 := by omega
  rcases p with p|p <;> rw [p] <;> cases decide (v.s.j i < k%v.s.degree) <;> rfl

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Strided
