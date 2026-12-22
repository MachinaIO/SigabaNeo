import ExpLUT.MulStageSuccess
import ExpLUT.Decompress

/-! Four-limb compact projection. One input coefficient has eight residues. Scale all eight by the indicated weight row and eliminate the upper four moduli in descending order. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


def lower (x r d q w : Nat) :=
  (((x+q-r%q)%q + (if d/2 < r then d%q else 0))%q)*w%q

structure Column extends MulTail.Lane where
  k : Nat
  highQ : Nat → Nat
  poly : Nat
  raw : Nat → Nat → Nat
  scaleBy : Nat → Nat
  inv : Nat → Nat → Nat
  digitY : Nat → Nat → Nat

def Column.modulus (p : Column) (j : Nat) := if j<4 then p.q j else p.highQ j
def Column.factors (p : Column) := p.ring+5312+128*(p.k%12)
def Column.value (p : Column) (i : Nat) : Nat → Nat → Nat
  | 0, j => p.raw j i*p.scaleBy j % p.modulus j
  | n+1, j => lower (p.value i n j) (p.value i n (7-n)) (p.modulus (7-n))
       (p.modulus j) (p.inv (7-n) j)

def Column.work (p : Column) : MulUpdate :=
  ⟨p.toLane,p.k,fun j i => p.value i 4 j,p.digitY,true⟩

structure Column.Good (p : Column) : Prop where
  ready : p.toLane.Ready
  shape : p.L=4
  k : p.k < 24
  q : ∀ j < 8, 1 < p.modulus j ∧ p.modulus j < 2^31
  x : ∀ j < 8, ∀ i < 16, p.raw j i < p.modulus j
  y : ∀ j < 4, ∀ i < 16, p.digitY j i < p.modulus j
  wt : ∀ j < 8, p.scaleBy j < p.modulus j
  div : ∀ t < 8, ∀ j < t, p.inv t j < p.modulus j
  src : p.poly+1024 ≤ B

end Projection
open Projection

theorem projection_lower {x r d q w : Nat}
    (hx : x<q) (hr : r<d) (hd : d<B) (hq : 2*q<B) (hw : w<q) :
    shoup (dcInput x r d q) w (w*B/q) q = lower x r d q w := by
  have pos : 0 < q := by omega
  have small : q < B := by omega
  have rb : r < B := by omega
  have rem {v : Nat} (h : v < B) : rem64 v q = v%q := by
    change v%B%(q%B) = _
    rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt small]
  have shift : shr d 1 = d/2 := by
    change (d%B) >>> 1 = d/2
    rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hd]
  let y := if d/2 < r then d%q else 0
  have hy : y < q := by unfold y; split; exact Nat.mod_lt _ pos; exact pos
  have h : dcInput x r d q = ((x+q-r%q)%q+y)%q := by
    rw [dcInput,rem rb,rem hd,diff_eq hx (Nat.mod_lt _ pos) hq,select,shift,
      Nat.mod_eq_of_lt (show d/2<B by omega),Nat.mod_eq_of_lt rb]
    change red (((x+q-r%q)%q+y)%B) q = _
    have := Nat.mod_lt (x+q-r%q) pos
    rw [Nat.mod_eq_of_lt (by omega),reduce hq (by omega)]
  rw [h,shoup_eq (Nat.mod_lt _ pos) hw hq]
  rfl

theorem projection_nearest {x r d q w : Nat} {z : Int}
    (hx : x<q) (hr : r<d) (hd : d<B) (hq : 2*q<B) (hw : w<q)
    (odd : Odd d) (low : (x:Int) ≡ z [ZMOD (q:Int)]) (high : (r:Int) = z%d)
    (inverse : d*w ≡ 1 [MOD q]) :
    lower x r d q w = (nearest d z % q).toNat := by
  rw [← projection_lower hx hr hd hq hw,dc_eq x r d q w z hx hq odd hd low high hw inverse]

theorem projection_value {p : Column} (ok : p.Good) (i n : Nat) {j : Nat} (hj : j<8) :
    p.value i n j < p.modulus j := by
  have pos : 0 < p.modulus j := by have := ok.q j hj; omega
  cases n <;> rw [Column.value] <;> exact Nat.mod_lt _ pos

theorem projection_good {p : Column} (ok : p.Good) : p.work.Good := by
  have h := ok.shape
  refine ⟨ok.ready,?_,?_,?_,?_⟩
  · change p.k < 6*p.L; rw [h]; exact ok.k
  all_goals
    intro j hj
    change j < p.L at hj
    have eq : p.modulus j = p.q j := ite_eq_left (by omega)
  · change 1 < p.q j ∧ p.q j < 2^31
    rw [← eq]; exact ok.q j (by omega)
  · intro i _
    change p.value i 4 j < p.q j
    rw [← eq]; exact projection_value ok i 4 (by omega)
  · intro i hi
    change p.digitY j i < p.q j
    rw [← eq]; exact ok.y j (by omega) i hi

#print axioms projection_lower
#print axioms projection_nearest
#print axioms projection_value
#print axioms projection_good
end ExpLUT
