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

def shoup (w m p : ℕ) (a x sh : NatWire C) :=
  let lo := (a.mul x).rem m
  let hi := (((a.mul sh).div w).mul (lit p)).rem m
  (correct p (((lo.add (lit m)).sub hi).rem m)).rem w

@[simp] theorem shoup_eq (w m p : ℕ) (a x sh : NatWire C) (r : C.Input) :
    (shoup w m p a x sh).read r =
      shoupWord w m p (a.read r) (x.read r) (sh.read r) := by
  simp only [shoup,read_rem,correct_eq,read_sub,read_add,read_mul,read_lit,read_div,shoupWord]

def product (p : ℕ) (a x sh : NatWire C) : NatWire C :=
  ofWord (a.wire.shareThree x.wire sh.wire fun y u v ↦
    let z := ofWord y
    let b := ofWord u
    let h := ofWord v
    let full := shoup B B p z b h
    let t := if 2^63 ≤ p then shoup B (B*B) p z b h
      else if p < 2^31 then mux (z.lt (lit L)) (shoup L L p z b (h.shr 32)) full
      else full
    t.low 64)

@[simp] theorem product_eq (p : ℕ) (a x sh : NatWire C) (r : C.Input) :
    (product p a x sh).read r = times p (a.read r) (x.read r) (sh.read r) := by
  have fit : times p (a.read r) (x.read r) (sh.read r) < B := times_lt ..
  unfold product
  let dst := times p (a.read r) (x.read r) (sh.read r)
  rw [read_ofWord]
  refine Eq.trans (congrArg BitVec.toNat (show _ = BitVec.ofNat 64 dst from ?_))
    ((BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt fit))
  apply Word.shareThree_eq
  intro D s y u v hy hu hv
  rw [bits_low]
  congr 1
  unfold dst
  simp only [apply_ite (fun t : NatWire D ↦ t.read s),read_mux,test_lt,read_lit,read_shr,
    shoup_eq,read_ofWord,hy,hu,hv,decide_eq_true_eq,times]
  unfold NatWire.read
  split_ifs <;> first | rfl | omega

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Modular
