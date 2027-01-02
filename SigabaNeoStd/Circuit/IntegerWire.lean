import SigabaNeoStd.Circuit.Unsigned.NatWire

/-! # Signed arithmetic on NAND wires

A public bias lets us keep exact integer values between explicit truncations.
The bias, shifts, constant divisors and all widths depend only on circuit shape.
-/

namespace SigabaNeo.Fixed
open Unsigned
set_option autoImplicit false
set_option maxHeartbeats 950000

structure IntWire (C : Context) where
  data : NatWire C
  bias : ℕ

namespace IntWire
variable {C : Context}

def read (a : IntWire C) (r : C.Input) : ℤ := (a.data.read r:ℤ) - a.bias

def lift (a : NatWire C) : IntWire C := ⟨a,0⟩

@[simp] theorem read_lift (a : NatWire C) (r : C.Input) : (lift a).read r = a.read r := by
  simp [lift,read]

def const (v : ℤ) : IntWire C := ⟨.lit v.toNat,(-v).toNat⟩

@[simp] theorem read_const (v : ℤ) (r : C.Input) : (const v).read r = v := by
  simp only [read,const,NatWire.read_lit]
  omega

def add (a b : IntWire C) : IntWire C := ⟨a.data.add b.data,a.bias+b.bias⟩

@[simp] theorem read_add (a b : IntWire C) (r : C.Input) :
    (a.add b).read r = a.read r + b.read r := by
  simp only [read,add,NatWire.read_add]
  omega

def neg (a : IntWire C) : IntWire C :=
  ⟨(NatWire.lit (2^a.data.width+a.bias)).sub a.data,2^a.data.width⟩

@[simp] theorem read_neg (a : IntWire C) (r : C.Input) : a.neg.read r = -a.read r := by
  simp only [read,neg,NatWire.read_sub,NatWire.read_lit]
  have := a.data.bound r
  omega

def sub (a b : IntWire C) := a.add b.neg

@[simp] theorem read_sub (a b : IntWire C) (r : C.Input) :
    (a.sub b).read r = a.read r - b.read r := by
  rw [sub,read_add,read_neg,sub_eq_add_neg]

def scale (a : IntWire C) (n : ℕ) : IntWire C :=
  if n = 0 then const 0
  else if n = 2^n.log2 then ⟨a.data.shl n.log2,a.bias*n⟩
  else ⟨a.data.mul (.lit n),a.bias*n⟩

@[simp] theorem read_scale (a : IntWire C) (n : ℕ) (r : C.Input) :
    (a.scale n).read r = a.read r * n := by
  unfold scale
  split
  · simp [*]
  split
  · rename_i e
    simp only [read,NatWire.read_shl,← e]
    push_cast
    ring
  · simp only [read,NatWire.read_mul,NatWire.read_lit]
    push_cast
    ring

/-- Use wiring for zero and power-of-two biases. In particular, a signed
word stored with a bias of half its range needs only one data product. -/
def mul (a b : IntWire C) : IntWire C :=
  let u := 2^a.data.width
  let v := 2^b.data.width
  ⟨a.data.share b.data fun x y ↦
      let lo := (x.mul y).add (.lit (a.bias*b.bias))
      let lx := NatWire.mulConst b.bias ((NatWire.lit u).sub x)
      let ly := NatWire.mulConst a.bias ((NatWire.lit v).sub y)
      lo.add (lx.add ly),
    u*b.bias+v*a.bias⟩

@[simp] theorem read_mul (a b : IntWire C) (r : C.Input) :
    (a.mul b).read r = a.read r * b.read r := by
  let u := 2^a.data.width
  let v := 2^b.data.width
  have e : (a.mul b).data.read r = (a.data.read r*b.data.read r+a.bias*b.bias) +
      (b.bias*(u-a.data.read r)+a.bias*(v-b.data.read r)) := by
    apply NatWire.read_share
    intro D s x y hx hy
    simp only [NatWire.read_add,NatWire.read_mul,NatWire.read_mulConst,NatWire.read_lit,
      NatWire.read_sub,hx,hy,u,v]
  unfold read
  rw [e]
  change _ - ((u*b.bias+v*a.bias:ℕ):ℤ) = _
  push_cast [Int.natCast_sub (show a.data.read r ≤ u from (a.data.bound r).le),
    Int.natCast_sub (show b.data.read r ≤ v from (b.data.bound r).le)]
  ring

def toNat (a : IntWire C) := a.data.sub (.lit a.bias)

@[simp] theorem read_toNat (a : IntWire C) (r : C.Input) :
    a.toNat.read r = (a.read r).toNat := by
  rw [toNat,NatWire.read_sub,NatWire.read_lit,read]
  omega

def magnitude (a : IntWire C) :=
  a.data.share (NatWire.lit a.bias) fun x b ↦ (x.sub b).add (b.sub x)

@[simp] theorem read_magnitude (a : IntWire C) (r : C.Input) :
    a.magnitude.read r = (a.read r).natAbs := by
  apply NatWire.read_share
  intro D s x b hx hb
  rw [NatWire.read_add,NatWire.read_sub,NatWire.read_sub,hx,hb,NatWire.read_lit,read]
  omega

def abs (a : IntWire C) := lift a.magnitude

@[simp] theorem read_abs (a : IntWire C) (r : C.Input) :
    a.abs.read r = |a.read r| := by rw [abs,read_lift,read_magnitude,Int.natCast_natAbs]

def lt (a b : IntWire C) :=
  (a.data.add (.lit b.bias)).lt (b.data.add (.lit a.bias))

@[simp] theorem test_lt (a b : IntWire C) (r : C.Input) :
    (a.lt b).test r = decide (a.read r < b.read r) := by
  apply Bool.eq_iff_iff.mpr
  rw [lt,NatWire.test_lt,decide_eq_true_eq,decide_eq_true_eq]
  simp only [NatWire.read_add,NatWire.read_lit,read]
  omega

def mux (f : Flag C) (a b : IntWire C) : IntWire C :=
  ⟨NatWire.mux f (a.data.add (.lit b.bias)) (b.data.add (.lit a.bias)),a.bias+b.bias⟩

@[simp] theorem read_mux (f : Flag C) (a b : IntWire C) (r : C.Input) :
    (mux f a b).read r = if f.test r then a.read r else b.read r := by
  simp only [read,mux,NatWire.read_mux,NatWire.read_add,NatWire.read_lit]
  split <;> omega

private def multiple (a : IntWire C) (n : ℕ) := a.bias/n+1

private def aligned (a : IntWire C) (n : ℕ) :=
  a.data.add (.lit (a.multiple n*n-a.bias))

private theorem align_eq (a : IntWire C) {n : ℕ} (h : n ≠ 0) (r : C.Input) :
    ((a.aligned n).read r:ℤ) = a.read r + (a.multiple n:ℤ)*n := by
  have le : a.bias ≤ a.multiple n*n := by
    rw [multiple,Nat.succ_mul,Nat.mul_comm (a.bias/n)]
    have := Nat.mod_add_div a.bias n
    have := Nat.mod_lt a.bias (Nat.pos_of_ne_zero h)
    omega
  rw [aligned,NatWire.read_add,NatWire.read_lit,Int.natCast_add,Int.natCast_sub le,
    Int.natCast_mul,read]
  omega

def div (a : IntWire C) (n : ℕ) : IntWire C :=
  if n = 0 then const 0 else ⟨(a.aligned n).div n,a.multiple n⟩

@[simp] theorem read_div (a : IntWire C) (n : ℕ) (r : C.Input) :
    (a.div n).read r = a.read r / n := by
  unfold div
  split
  · simp [*]
  · rename_i h
    simp only [read,NatWire.read_div,Int.natCast_ediv]
    rw [align_eq _ h,Int.add_mul_ediv_right _ _ (by omega),read]
    omega

def rem (a : IntWire C) (n : ℕ) : IntWire C :=
  if n = 0 then a else lift ((a.aligned n).rem n)

@[simp] theorem read_rem (a : IntWire C) (n : ℕ) (r : C.Input) :
    (a.rem n).read r = a.read r % n := by
  unfold rem
  split
  · simp [*]
  · rename_i h
    rw [read_lift,NatWire.read_rem,Int.natCast_emod,align_eq _ h,Int.add_mul_emod_self_right]

def unsigned (a : IntWire C) (w : ℕ) := (a.rem (2^w)).toNat

@[simp] theorem read_unsigned (a : IntWire C) (w : ℕ) (r : C.Input) :
    (a.unsigned w).read r = (a.read r % 2^w).toNat := by
  rw [unsigned,read_toNat,read_rem,Int.natCast_pow,Int.cast_ofNat_Int]

/-- Interpret the low w bits in two's complement, with a shared sign test. -/
def signed (w : ℕ) (a : NatWire C) : IntWire C :=
  ⟨(a.clip w).share (.lit (2^w)) fun x b ↦
    NatWire.mux (x.lt (.lit (2^(w-1)))) (x.add b) x,2^w⟩

theorem read_signed (w : ℕ) (a : NatWire C) (r : C.Input) :
    (signed w a).read r =
      if a.read r % 2^w < 2^(w-1) then ((a.read r % 2^w:ℕ):ℤ)
      else ((a.read r % 2^w:ℕ):ℤ) - 2^w := by
  have e : (signed w a).data.read r =
      if a.read r % 2^w < 2^(w-1) then a.read r % 2^w+2^w else a.read r % 2^w := by
    apply NatWire.read_share
    intro D s x b hx hb
    simp only [NatWire.read_mux,NatWire.read_add,NatWire.test_lt,hx,hb,NatWire.read_clip,
      NatWire.read_lit,decide_eq_true_eq]
  rw [read,e]
  change _ - ((2^w:ℕ):ℤ) = _
  split <;> push_cast <;> omega

/-- Balanced accumulation of a strided or contiguous range. The width
grows by at most one bit per level of the addition tree. -/
def sumRange (f : ℕ → IntWire C) (start n : ℕ) : IntWire C :=
  if _h : n ≤ 1 then
    if n = 0 then .const 0 else f start
  else
    (sumRange f start (n/2)).add (sumRange f (start+n/2) (n-n/2))
termination_by n
decreasing_by all_goals omega

theorem read_sumRange (f : ℕ → IntWire C) (r : C.Input) (acc : ℕ → ℤ)
    (step : ∀ j, acc (j+1) = acc j + (f j).read r) (start n : ℕ) :
    acc start + (sumRange f start n).read r = acc (start+n) := by
  induction n using Nat.strong_induction_on generalizing start with
  | ind n ih =>
    rw [sumRange]
    split
    · by_cases hn : n = 0
      · simp [hn]
      · rw [show n = 1 by omega,ite_eq_right (by decide),step start]
    · rw [read_add,← add_assoc,ih (n/2) (by omega),ih (n-n/2) (by omega),
        show start+n/2+(n-n/2) = start+n by omega]

end IntWire
end SigabaNeo.Fixed
