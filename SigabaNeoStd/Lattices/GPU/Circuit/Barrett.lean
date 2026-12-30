import SigabaNeoStd.Lattices.GPU.Run.Product.Values
import SigabaNeoStd.Lattices.GPU.Circuit.Reduction

/-! Barrett multiplication with two dynamic table words and both corrections.
The accumulator is bound once at each step, irrespective of the digit count. -/
namespace SigabaNeo.Lattices.GPU.Product
open Fixed.Unsigned

variable {C : Context}

def mulNet (q r a b : U64 C) : U64 C :=
  let lo := b.mul a
  let shifted := bitOr (shr lo 50) (shl (b.high a) 14)
  let rem := lo.sub ((shifted.high r).mul q)
  Rns.correctNet q (Rns.correctNet q rem)

def net : Ops (U64 C) := ⟨.lit 0, fun q a b => Rns.correctNet q (a.add b), mulNet⟩

theorem mulNet_value (q r a b : U64 C) (x : C.Input) :
    (mulNet q r a b).value x = mul (q.value x) (r.value x) (a.value x) (b.value x) := by
  simp only [mulNet, mul, estimateRem, Rns.value_correctNet, Word.value_mul,
    Word.value_sub, value_hi, value_shl, value_shr, value_bitOr]

theorem acc_value (n : ℕ) (a b : Wires C) (q r : U64 C) (x : C.Input) (i base k : ℕ) :
    (acc net n a b q r i base k).value x =
      acc raw n (fun j => (a j).value x) (fun j => (b j).value x)
        (q.value x) (r.value x) i base k := by
  induction k with
  | zero => exact Word.value_lit _ _
  | succ k ih =>
    simp only [acc]
    change (Rns.correctNet q ((mulNet q r (a (k*n+i)) (b ((base+k)*n+i))).add (acc net n a b q r i base k))).value x = _
    rw [Rns.value_correctNet, Word.value_add, mulNet_value, ih]
    rfl

theorem paired_value (d n : ℕ) (a b t : Wires C) (x : C.Input) (j : ℕ) :
    (paired net d n a b t j).value x = paired raw d n (fun i => (a i).value x) (fun i => (b i).value x)
      (fun i => (t i).value x) j :=
  acc_value _ _ _ _ _ _ _ _ _

end SigabaNeo.Lattices.GPU.Product
