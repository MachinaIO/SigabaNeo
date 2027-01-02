import SigabaNeoStd.Lattices.GPU.Runtime.BitOps
import SigabaNeoStd.Lattices.GPU.Reciprocal

namespace SigabaNeo.Lattices.GPU.Runtime.Wide
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

/-! Multiplication and two-word division. Both PTX instruction orders for
the low addend and both final comparison forms feed the same Barrett proof.
A zero modulus word represents the natural modulus 2^64. -/
open DoubleWord Reduction
local notation "B" => (2^64 : ℕ)
variable {x y p : ℕ}

def mu (p : ℕ) := limbs (Barrett.reciprocal p)

/-- The first low addition has its two sources in reverse order. -/
def bump (v : Pair) (x : ℕ) :=
  let lo := add (up v.1) (up x)
  (down lo,down (add (up v.2) (add (up 0) (carry lo base))))

theorem bump_eq (v : Pair) (x : ℕ) : bump v x = addWord x v := by
  have comm : add (up v.1) (up x) = add (up x) (up v.1) :=
    congrArg (· % 2^128) (Nat.add_comm ..)
  rw [bump,addWord,comm]

def estimate (v w : Pair) :=
  let a := bump (mul v.1 w.2) (DoubleWord.high v.1 w.1)
  let b := addWord a.2 (mul v.2 w.2)
  let c := addWord a.1 (mul v.2 w.1)
  addWord b.1 (c.2,b.2)

theorem estimate_eq (v w : Pair) : estimate v w = Reciprocal.estimate v w := by
  rw [estimate,bump_eq];rfl

def reduce (v : Pair) (p : ℕ) :=
  Reciprocal.correct (diff v (timesWord (estimate v (mu p)) (p%B))) (p%B)

def product (x y p : ℕ) := reduce (mul x y) p

theorem torus (hx : x < B*B) (q : ℕ) :
    Reciprocal.correct (diff (limbs x) (timesWord (limbs q) 0)) 0 = x%B := by
  have l : q*0 ≤ x := by simp
  rw [timesWord_eq (by decide) (l.trans_lt hx),diff_eq hx l,Nat.mul_zero,Nat.sub_zero]
  simp only [Reciprocal.correct,
    show ∀ k, AluOp.apply .selp [0,0,k] = 0 from fun k => by simp [AluOp.apply]]
  rw [minus_eq _ 0 (Nat.zero_le _)]
  change (x%B+B-0)%B = x%B
  omega

theorem reduce_eq (hx : x < B*B) (hp : 0 < p) (lim : p ≤ B) :
    reduce (limbs x) p = x%p := by
  rw [reduce,estimate_eq,mu]
  rcases lim.eq_or_lt with rfl|lt
  · rw [Nat.mod_self,Reciprocal.estimate_eq hx (Reciprocal.reciprocal_lt B)]
    exact torus hx _
  · rw [Nat.mod_eq_of_lt lt]
    exact Reciprocal.reduce_eq hx hp lt

theorem product_eq (hx : x < B) (hy : y < B) (hp : 0 < p) (lim : p ≤ B) :
    product x y p = x*y%p := by
  rw [product,mul_eq hx hy,reduce_eq (prod_lt hx hy) hp lim]

theorem join (hx : x < B) (y : ℕ) :
    (x,y) = limbs (y*B+x) := by
  apply Prod.ext
  · exact (Nat.mul_add_mod_of_lt hx).symm
  · change y = (y*B+x)/B
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (show 0 < B by decide),Nat.div_eq_of_lt hx,zero_add]

theorem pair_eq (hx : x < B) (hy : y < B) (hp : 0 < p) (lim : p ≤ B) :
    reduce (x,y) p = (y*B+x)%p := by
  rw [join hx y,reduce_eq (Coord.pack hy hx) hp lim]

/-! Some compiled products explicitly retain a zero high word. -/
def padded (a b : ℕ) : Pair :=
  (low a b,plus (DoubleWord.high a b) (low a 0))

def paddedEstimate (v w : Pair) :=
  let a := bump (padded v.1 w.2) (DoubleWord.high v.1 w.1)
  let b := addWord a.2 (padded v.2 w.2)
  let c := addWord a.1 (padded v.2 w.1)
  addWord b.1 (c.2,b.2)

def paddedTimes (v : Pair) (p : ℕ) :=
  (low v.1 p,plus (plus (DoubleWord.high v.1 p) (low v.1 0)) (low v.2 p))

theorem trim (a b : ℕ) : plus (DoubleWord.high a b) (low a 0) = DoubleWord.high a b := by
  have bound : DoubleWord.high a b < B := by
    change ofInt 64 (Lachesis.product 64 false a b / 2^64) < B
    unfold ofInt
    have h := Int.emod_lt_of_pos (Lachesis.product 64 false a b / 2^64) (show (0:ℤ) < 2^64 by decide)
    omega
  rw [plus_eq,low_eq,Nat.mul_zero,Nat.zero_mod,add_zero,Nat.mod_eq_of_lt bound]

def correction (r : Pair) (p : ℕ) :=
  let eq := AluOp.apply (.setp .eq 64 true) [r.2,0]
  let a := IntOp.choose (2^32-1) 0 (IntOp.ltU 64 r.2 0)
  let b := IntOp.choose (2^32-1) 0 (IntOp.ltU 64 r.1 p)
  let flag := AluOp.apply (.and 32) [IntOp.choose b a eq,1]
  let k := AluOp.apply (.setp .eq 32 false) [flag,1]
  minus r.1 (IntOp.choose 0 p k)

theorem correction_eq (r : Pair) (p : ℕ) :
    correction r p = Reciprocal.correct r p := by
  have z : IntOp.ltU 64 r.2 0 = IntOp.bit false := by
    simp [IntOp.ltU,AluOp.apply,Cmp.on,Cmp.test,IntOp.bit]
    omega
  rw [correction,z,Reciprocal.correct]
  change minus r.1 (IntOp.choose 0 p
    (AluOp.apply (.setp .eq 32 false)
      [AluOp.apply (.and 32)
        [IntOp.choose (IntOp.choose (2^32-1) 0 (IntOp.bit (Cmp.lt.on 64 false r.1 p)))
          (IntOp.choose (2^32-1) 0 (IntOp.bit false)) (IntOp.bit (Cmp.eq.on 64 true r.2 0)),1],1])) =
    minus r.1 (IntOp.choose 0 p (IntOp.both (IntOp.bit (Cmp.eq.on 64 true r.2 0))
      (IntOp.bit (Cmp.lt.on 64 false r.1 p))))
  cases Cmp.lt.on 64 false r.1 p <;> cases Cmp.eq.on 64 true r.2 0 <;> rfl

def scale (a b p : ℕ) :=
  let v := mul a b
  correction (diff v (paddedTimes (paddedEstimate v (mu p)) (p%B))) (p%B)

theorem scale_eq (hx : x < B) (hy : y < B) (hp : 0 < p) (lim : p ≤ B) :
    scale x y p = x*y%p := by
  have m (a b : ℕ) : padded a b = mul a b := by rw [padded,trim];rfl
  have t (v : Pair) (p : ℕ) : paddedTimes v p = timesWord v p := by
    rw [paddedTimes,trim];rfl
  simp only [scale,correction_eq,t,paddedEstimate,m]
  exact product_eq hx hy hp lim

end SigabaNeo.Lattices.GPU.Runtime.Wide
