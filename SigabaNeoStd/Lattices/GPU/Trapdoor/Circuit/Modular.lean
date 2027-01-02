import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Words

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Modular
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Transform
variable {C : Context}

local notation "B" => (2^64 : ℕ)
local notation "L" => (2^32 : ℕ)

/-- Keep the high bit of the difference until the final correction.
The incoming data can be unreduced, including the twiddle and its factor. -/
def correct (p : ℕ) (a : NatWire C) : NatWire C :=
  a.share (lit p) fun x q ↦ mux (x.lt q) x (x.sub q)

@[simp] theorem correct_eq (p : ℕ) (a : NatWire C) (r : C.Input) :
    (correct p a).read r = if p ≤ a.read r then a.read r - p else a.read r := by
  apply read_share
  intro D s x q hx hq
  simp only [read_mux,test_lt,hx,hq,read_lit,read_sub,decide_eq_true_eq]
  split_ifs <;> omega

def add64 (a b : NatWire C) (p : ℕ) :=
  a.share b fun x y ↦
    ((x.add y).clip 64).share x fun t z ↦
      mux ((t.lt z).or (t.lt (lit p)).inv)
        (((t.add (lit B)).sub (lit p)).clip 64) t

@[simp] theorem add64_eq (a b : NatWire C) (p : ℕ) (r : C.Input) :
    (add64 a b p).read r = Dot.addMod64 (a.read r) (b.read r) p := by
  apply read_share
  intro D s x y hx hy
  apply read_share
  intro E t z w hz hw
  simp only [read_mux,Flag.test_or,Flag.test_inv,test_lt,read_lit,read_clip,read_add,
    read_sub,hz,hw,hx,hy,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_false_iff_not,not_lt,Dot.addMod64]

def subWord (w p : ℕ) (a b : NatWire C) :=
  a.share b fun x y ↦
    let c := mux (x.lt y) (lit p) (lit 0)
    (c.add (((x.add (lit w)).sub y).rem w)).rem w

@[simp] theorem subWord_eq (w p : ℕ) (a b : NatWire C) (r : C.Input) :
    (subWord w p a b).read r =
      ((if a.read r < b.read r then p else 0)+(a.read r+w-b.read r)%w)%w := by
  apply read_share
  intro D s x y hx hy
  simp only [read_rem,read_add,read_mux,test_lt,read_lit,read_sub,hx,hy,decide_eq_true_eq]

private def reduceProduct (w m p : ℕ) (ax a sh : NatWire C) :=
  let lo := ax.rem m
  let hi := (((a.mul sh).div w).mul (lit p)).rem m
  (correct p (((lo.add (lit m)).sub hi).rem m)).rem w

private theorem reduceProduct_eq (w m p : ℕ) (ax a sh : NatWire C) (r : C.Input) {x : ℕ}
    (h : ax.read r = a.read r * x) :
    (reduceProduct w m p ax a sh).read r = shoupWord w m p (a.read r) x (sh.read r) := by
  simp only [reduceProduct,read_rem,correct_eq,read_sub,read_add,read_mul,read_lit,read_div,
    h,shoupWord]

/-- Compact factors use opposite halves of the two 64-bit table entries.
In both widths, pin the operand before using it in the product and estimate. -/
def product32 (p : ℕ) (a x sh : NatWire C) :=
  ofWord (a.wire.shareThree (x.low 32) (sh.shr 32).wire fun y u v ↦
    (reduceProduct L L (p%L) ((ofWord y).mul (ofWord u)) (ofWord y) (ofWord v)).low 32)

@[simp] theorem product32_eq (p : ℕ) (a x sh : NatWire C) (r : C.Input) :
    (product32 p a x sh).read r =
      shoupWord L L (p%L) (a.read r) (x.read r%L) (sh.read r/L) := by
  rw [product32,read_ofWord]
  let dst := shoupWord L L (p%L) (a.read r) (x.read r%L) (sh.read r/L)
  refine Eq.trans (congrArg BitVec.toNat (show _ = BitVec.ofNat 32 dst from ?_))
    ((BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (show dst < L from Nat.mod_lt _ (by decide))))
  apply Word.shareThree_eq
  intro D s y u v hy hu hv
  have e : (ofWord v).read s = sh.read r / L := by
    exact (congrArg BitVec.toNat hv).trans (read_shr ..)
  rw [bits_low,reduceProduct_eq _ _ _ _ _ _ _ (read_mul ..),e,read_ofWord,hy,
    read_ofWord,hu,bits_low,BitVec.toNat_ofNat]
  rfl

/-- For a small prime and an arbitrary wide operand either reduction can
be selected. Both consume the same full product. Truncating the estimate's
operand is sound only on the branch guarded by the value test. -/
private def wide (p : ℕ) (a x sh : NatWire C) :=
  a.wire.shareThree x.wire sh.wire fun y u v ↦
    ((ofWord y).mul (ofWord u)).wire.shareThree y v fun t i j ↦
      let ax := ofWord t
      let z := ofWord i
      let h := ofWord j
      let full := reduceProduct B (if 2^63 ≤ p then B*B else B) p ax z h
      if p < 2^31 then
        let small := reduceProduct L L p ax (z.clip 32) (h.shr 32)
        (mux (z.lt (lit L)) small full).low 64
      else full.low 64

private theorem wide_eq (p : ℕ) (a x sh : NatWire C) (r : C.Input) :
    (wide p a x sh).bits r = BitVec.ofNat 64 (times p (a.read r) (x.read r) (sh.read r)) := by
  apply Word.shareThree_eq
  intro D s y u v hy hu hv
  apply Word.shareThree_eq
  intro E e t i j ht hi hj
  have ha : (ofWord i).read e = a.read r := congrArg BitVec.toNat (hi.trans hy)
  have hh : (ofWord j).read e = sh.read r := congrArg BitVec.toNat (hj.trans hv)
  have hx : (ofWord t).read e = (ofWord i).read e * x.read r := by
    rw [ha,read_ofWord,ht]
    exact (read_mul (ofWord y) (ofWord u) s).trans
      (congrArg₂ (· * ·) (congrArg BitVec.toNat hy) (congrArg BitVec.toNat hu))
  rw [times]
  by_cases hp : p < 2^31
  · have hp' : ¬ 2^63 ≤ p := by omega
    simp only [hp,hp',ite_true,ite_false,true_and,bits_low,read_mux,
      test_lt,read_lit,ha,decide_eq_true_eq]
    by_cases h : a.read r < L
    · have hz : ((ofWord i).clip 32).read e = (ofWord i).read e := by
        rw [read_clip,ha,Nat.mod_eq_of_lt h]
      have hax : (ofWord t).read e = ((ofWord i).clip 32).read e * x.read r := by
        rw [hz]; exact hx
      simp only [h,ite_true,reduceProduct_eq _ _ _ _ _ _ _ hax,hz,ha,read_shr,hh]
    · simp only [h,ite_false,reduceProduct_eq _ _ _ _ _ _ _ hx,ha,hh]
  · rw [ite_eq_right hp,bits_low,reduceProduct_eq _ _ _ _ _ _ _ hx,ha,hh]
    simp only [hp,false_and,ite_false]
    split <;> rfl

/-- Keep the short output width for subsequent twists. In particular the
ordinary inverse scratch transform can chain two compact multiplications
even when the degree is outside the tiled kernel's range. -/
def product (p : ℕ) (a x sh : NatWire C) : NatWire C :=
  if p < 2^31 ∧ a.width ≤ 32 then product32 p a x sh else ofWord (wide p a x sh)

@[simp] theorem product_eq (p : ℕ) (a x sh : NatWire C) (r : C.Input) :
    (product p a x sh).read r = times p (a.read r) (x.read r) (sh.read r) := by
  rw [product]
  split
  · rename_i h
    have ha : a.read r < L := (a.bound r).trans_le (Nat.pow_le_pow_right (by decide) h.2)
    rw [product32_eq,Nat.mod_eq_of_lt (show p < L by omega),times,
      ite_eq_right (show ¬ 2^63 ≤ p by omega),ite_eq_left ⟨h.1,ha⟩,
      shoupWord,shoupWord,Nat.mul_mod_mod]
  · rw [read_ofWord,wide_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (times_lt ..)]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Modular
