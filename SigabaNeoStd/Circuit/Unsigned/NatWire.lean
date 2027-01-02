import SigabaNeoStd.Circuit.Unsigned.PublicDivision

/-! # Nonnegative integers on NAND wires

The width is a construction-time bound. Addition adds a carry bit, multiplication
keeps the full product and subtraction saturates at zero. Reduction and truncation
shrink the bound before the next operation. No operand value is needed to build a net.
-/
namespace SigabaNeo.Fixed.Unsigned
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {C : Context} {m n : ℕ}

structure NatWire (C : Context) where
  width : ℕ
  wire : Word C width

namespace NatWire

def read (a : NatWire C) (r : C.Input) := (a.wire.bits r).toNat

theorem bound (a : NatWire C) (r : C.Input) : a.read r < 2^a.width := (a.wire.bits r).isLt

def ofWord (x : Word C n) : NatWire C := ⟨n,x⟩

@[simp] theorem read_ofWord (x : Word C n) (r : C.Input) :
    (ofWord x).read r = (x.bits r).toNat := rfl

def lit (v : ℕ) : NatWire C := ofWord (.constant (v.log2+1) v)

@[simp] theorem read_lit (v : ℕ) (r : C.Input) : (lit v).read r = v := by
  rw [lit,read_ofWord,Word.bits_constant,BitVec.toNat_ofNat,Nat.mod_eq_of_lt Nat.lt_log2_self]

def low (a : NatWire C) (n : ℕ) : Word C n := a.wire.slice 0 n

@[simp] theorem bits_low (a : NatWire C) (n : ℕ) (r : C.Input) :
    (a.low n).bits r = BitVec.ofNat n (a.read r) := by
  apply BitVec.eq_of_toNat_eq
  rw [low,Word.bits_slice,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_ofNat]
  rfl

theorem low_eq (a : NatWire C) (r : C.Input) (h : a.width ≤ n) :
    ((a.low n).bits r).toNat = a.read r := by
  rw [bits_low,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    ((a.bound r).trans_le (Nat.pow_le_pow_right (by decide) h))]

def clip (a : NatWire C) (n : ℕ) := ofWord (a.low n)

@[simp] theorem read_clip (a : NatWire C) (n : ℕ) (r : C.Input) :
    (a.clip n).read r = a.read r % 2^n := by rw [clip,read_ofWord,bits_low,BitVec.toNat_ofNat]

def shr (a : NatWire C) (k : ℕ) := ofWord (a.wire.slice k (a.width-k))

@[simp] theorem read_shr (a : NatWire C) (k : ℕ) (r : C.Input) :
    (a.shr k).read r = a.read r / 2^k := by
  rw [shr,read_ofWord,Word.bits_slice,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add]
  exact (a.bound r).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

def shl (a : NatWire C) (k : ℕ) := ofWord (a.wire.cat (.constant k 0))

@[simp] theorem read_shl (a : NatWire C) (k : ℕ) (r : C.Input) :
    (a.shl k).read r = a.read r * 2^k := by
  rw [shl,read_ofWord,Word.bits_cat,BitVec.toNat_append_eq_mul_add,Word.bits_constant,
    BitVec.toNat_ofNat,Nat.zero_mod,Nat.add_zero]
  rfl

def add (a b : NatWire C) : NatWire C :=
  let w := max a.width b.width + 1
  ofWord ((a.low w).add (b.low w))

@[simp] theorem read_add (a b : NatWire C) (r : C.Input) :
    (a.add b).read r = a.read r + b.read r := by
  let k := max a.width b.width
  have ha := (a.bound r).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ b.width))
  have hb := (b.bound r).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right a.width _))
  change ((a.low (k+1) |>.add (b.low (k+1))).bits r).toNat = _
  rw [Word.bits_add,BitVec.toNat_add,low_eq _ _ (by unfold k; omega),
    low_eq _ _ (by unfold k; omega),pow_succ,Nat.mod_eq_of_lt (by unfold k; omega)]

def lt (a b : NatWire C) : Flag C :=
  let w := max a.width b.width
  (a.low w).lt (b.low w)

@[simp] theorem test_lt (a b : NatWire C) (r : C.Input) :
    (a.lt b).test r = decide (a.read r < b.read r) := by
  unfold lt
  rw [Word.test_lt,low_eq _ _ (le_max_left ..),low_eq _ _ (le_max_right ..)]

def eq (a b : NatWire C) : Flag C :=
  let w := max a.width b.width
  (a.low w).eq (b.low w)

@[simp] theorem test_eq (a b : NatWire C) (r : C.Input) :
    (a.eq b).test r = decide (a.read r = b.read r) := by
  unfold eq
  rw [Word.test_eq,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,← BitVec.toNat_inj,low_eq _ _ (le_max_left ..),low_eq _ _ (le_max_right ..)]

def mux (f : Flag C) (a b : NatWire C) : NatWire C :=
  let w := max a.width b.width
  ofWord (Word.choose f (a.low w) (b.low w))

@[simp] theorem read_mux (f : Flag C) (a b : NatWire C) (r : C.Input) :
    (mux f a b).read r = if f.test r then a.read r else b.read r := by
  unfold mux
  rw [read_ofWord,Word.bits_choose]
  split
  · exact low_eq _ _ (le_max_left ..)
  · exact low_eq _ _ (le_max_right ..)

def bit (f : Flag C) : NatWire C := ofWord f.word

@[simp] theorem read_bit (f : Flag C) (r : C.Input) :
    (bit f).read r = (f.test r).toNat := BitVec.toNat_ofBool _

/-- Bind both operands before the comparison and subtraction. -/
def sub (a b : NatWire C) : NatWire C :=
  let w := max a.width b.width
  ofWord ((a.low w).share (b.low w) fun x y ↦
    Word.choose (x.lt y) (.constant w 0) (x.sub y))

private theorem sat_sub (x y : Word C n) (r : C.Input) :
    ((Word.choose (x.lt y) (.constant n 0) (x.sub y)).bits r).toNat =
      (x.bits r).toNat - (y.bits r).toNat := by
  have hx := (x.bits r).isLt
  simp only [Word.bits_choose,Word.test_lt,decide_eq_true_eq]
  split
  · rw [Word.bits_constant,BitVec.toNat_ofNat,Nat.zero_mod]; omega
  · rw [Word.bits_sub,BitVec.toNat_sub,show 2^n-(y.bits r).toNat+(x.bits r).toNat =
        (x.bits r).toNat-(y.bits r).toNat+2^n by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

@[simp] theorem read_sub (a b : NatWire C) (r : C.Input) :
    (a.sub b).read r = a.read r - b.read r := by
  unfold sub
  rw [read_ofWord,Word.bits_share]
  erw [sat_sub]
  change ((a.low (max a.width b.width)).bits r).toNat -
    ((b.low (max a.width b.width)).bits r).toNat = _
  rw [low_eq _ _ (le_max_left ..),low_eq _ _ (le_max_right ..)]

def mul (a b : NatWire C) : NatWire C :=
  let w := max 1 (max a.width b.width)
  ofWord ((a.low w).fullMul (b.low w) (by omega))

@[simp] theorem read_mul (a b : NatWire C) (r : C.Input) :
    (a.mul b).read r = a.read r * b.read r := by
  unfold mul
  rw [read_ofWord,Word.bits_fullMul,low_eq _ _ (by omega),low_eq _ _ (by omega)]

def div (a : NatWire C) (d : ℕ) : NatWire C :=
  if d = 0 then lit 0
  else if d = 2^d.log2 then a.shr d.log2 else ofWord (PublicDivision.quotient d a.wire)

@[simp] theorem read_div (a : NatWire C) (d : ℕ) (r : C.Input) :
    (a.div d).read r = a.read r / d := by
  unfold div
  split
  · simp [*]
  split
  · rename_i h
    rw [read_shr,← h]
  · rw [read_ofWord,PublicDivision.quotient_eq _ (by omega)]
    rfl

def rem (a : NatWire C) (d : ℕ) : NatWire C :=
  if d = 0 then a
  else if d = 2^d.log2 then a.clip d.log2
  else (ofWord (PublicDivision.remainder d a.wire)).clip (d.log2+1)

@[simp] theorem read_rem (a : NatWire C) (d : ℕ) (r : C.Input) :
    (a.rem d).read r = a.read r % d := by
  unfold rem
  split
  · simp [*]
  split
  · rename_i h
    rw [read_clip,← h]
  · have hd : 0 < d := by omega
    rw [read_clip,read_ofWord,PublicDivision.remainder_eq _ hd,
      Nat.mod_eq_of_lt ((Nat.mod_lt _ hd).trans Nat.lt_log2_self)]
    rfl

/-- Multiplication by a public power of two is only a change of pins. -/
def mulConst (k : ℕ) (a : NatWire C) :=
  if k = 0 then lit 0 else if k = 2^k.log2 then a.shl k.log2 else (lit k).mul a

@[simp] theorem read_mulConst (k : ℕ) (a : NatWire C) (r : C.Input) :
    (mulConst k a).read r = k * a.read r := by
  rw [mulConst]
  split
  · simp [*]
  split
  · rename_i h
    rw [read_shl,← h,Nat.mul_comm]
  · rw [read_mul,read_lit]

/-- Read both results of a single division. Public power-of-two divisors
split the input wires directly. -/
def divRem (d : ℕ) (z : Word C n) : Word C (n+n) :=
  if d = 0 ∨ d = 2^d.log2 then
    z.share (.constant 0 0) fun x _ ↦
      let a := ofWord x
      ((a.div d).low n).cat ((a.rem d).low n)
  else PublicDivision.divide d z n

theorem divRem_eq (d : ℕ) (z : Word C n) (r : C.Input) :
    (divRem d z).bits r =
      PublicDivision.pairBits n ((z.bits r).toNat/d) ((z.bits r).toNat%d) := by
  rw [divRem]
  split
  · apply Word.share_eq
    intro D s a _ ha _
    rw [Word.bits_cat,bits_low,bits_low,read_div,read_rem,read_ofWord,ha]; rfl
  · have hd : 0 < d := by omega
    exact PublicDivision.divide_eq z hd rfl
      ((z.bits r).isLt.trans_le (Nat.le_mul_of_pos_left _ hd))

/-- Share both inputs in the schedule and in the printed formula. The body can
choose its own result width, so there is no implicit narrowing at a loop boundary. -/
def share (a b : NatWire C)
    (f : {D : Context} → NatWire D → NatWire D → NatWire D) : NatWire C :=
  let body := f (ofWord (Word.first C a.width b.width))
    (ofWord (Word.second C a.width b.width))
  ofWord (a.wire.bindBody b.wire body.wire)

theorem read_share (a b : NatWire C)
    (f : {D : Context} → NatWire D → NatWire D → NatWire D) (r : C.Input) {v : ℕ}
    (step : ∀ {D : Context} (s : D.Input) (x y : NatWire D),
      x.read s = a.read r → y.read s = b.read r → (f x y).read s = v) :
    (a.share b f).read r = v :=
  step (D:=C.extend a.width b.width) ((a.wire.bits r,b.wire.bits r),r)
    (ofWord (Word.first ..)) (ofWord (Word.second ..)) rfl rfl

end NatWire
end SigabaNeo.Fixed.Unsigned
