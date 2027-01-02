import SigabaNeoStd.Circuit.Unsigned.Bind

/-!
# Restoring division by a public integer

Ignore leading positions already known to be below the divisor. Each
remaining position needs one addition on a register sized to the divisor
and one mux. The high bit of the sum is both the mux control and the next
quotient bit. Shifts and quotient insertion are just wiring.
-/
namespace SigabaNeo.Fixed.Unsigned.PublicDivision

set_option autoImplicit false
set_option maxHeartbeats 800000
variable {C : Context} {n d k x w : ℕ} {r : C.Input}

def pairBits (n q m : ℕ) := BitVec.ofNat n q ++ BitVec.ofNat n m

private def trial (d : ℕ) (y : Word C (w+1)) :=
  (y.slice 0 (w+2)).add (.constant _ (2^(w+1)-d))

private def update (d : ℕ) (q : Word C n) (y : Word C (w+1)) :=
  (trial d y).share (q.cat y) fun a b ↦
    let take := a.pin (w+1)
    let next := ((b.slice (w+1) n).cat take.word).slice 0 n
    let rem := Word.choose take (a.slice 0 w) (b.slice 0 w)
    next.cat (rem.slice 0 n)

private def rows (d : ℕ) (a : Word C n) : ℕ → ℕ → Word C (n+n)
  | i, 0 => (Word.constant n 0).cat (a.slice i n)
  | i, k+1 =>
    (rows d a (i+1) k).share (a.pin i).word fun v b ↦
      update d (v.slice n n) (((v.slice 0 n).slice 0 (d.log2+1)).cat b)

/-- The last argument is a public upper bound on the number of quotient bits. -/
def divide (d : ℕ) (a : Word C n) (k : ℕ) :=
  a.share (.constant 0 0) fun b _ ↦ rows d b 0 (min k (n-d.log2))

private theorem low (a : Word C n) (k : ℕ) :
    ((a.slice 0 k).bits r).toNat = (a.bits r).toNat % 2^k := by
  rw [Word.bits_slice,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]

private theorem trial_eq {y : Word C (w+1)} (h : d < 2^w) :
    ((trial d y).bits r).toNat = 2^(w+1)+(y.bits r).toNat-d := by
  have hy := (y.bits r).isLt
  have hw : d < 2^(w+1) := by rw [pow_succ]; omega
  rw [trial,Word.bits_add,BitVec.toNat_add,low,Word.bits_constant,BitVec.toNat_ofNat,
    show 2^(w+2) = 2^(w+1)*2 from pow_succ _ _]
  rw [Nat.mod_eq_of_lt (by omega : (y.bits r).toNat < 2^(w+1)*2),
    Nat.mod_eq_of_lt (by omega : 2^(w+1)-d < 2^(w+1)*2),Nat.mod_eq_of_lt (by omega)]
  omega

private theorem decision {a : Word C (w+2)} {y : ℕ}
    (hd : d < 2^w) (hy : y < d*2) (ha : (a.bits r).toNat = 2^(w+1)+y-d) :
    (a.pin (w+1)).test r = decide (d ≤ y) := by
  rw [Word.test_pin,ha]
  by_cases h : d ≤ y
  · have e : (2^(w+1)+y-d)/2^(w+1) = 1 := by
      apply Nat.div_eq_of_lt_le <;> rw [pow_succ] <;> omega
    rw [e,decide_eq_true h]; rfl
  · rw [Nat.div_eq_of_lt (by rw [pow_succ]; omega),decide_eq_false h]; rfl

private theorem update_eq {q : Word C n} {y : Word C (w+1)} (hd : 0 < d) (hw : d < 2^w)
    (hq : (q.bits r).toNat = x/(d*2)) (hy : (y.bits r).toNat = x%(d*2)) :
    (update d q y).bits r = pairBits n (x/d) (x%d) := by
  have h := Nat.mod_lt x (by omega : 0 < d*2)
  apply Word.share_eq
  intro D s a b ha hb
  have ht : (a.bits s).toNat = 2^(w+1)+x%(d*2)-d := by rw [ha,trial_eq hw,hy]
  have take := decision hw h ht
  have q' : ((b.slice (w+1) n).bits s).toNat = x/(d*2) := by
    rw [Word.bits_slice,hb,Word.bits_cat,BitVec.extractLsb'_append_eq_left,hq]
  have lo : ((b.slice 0 w).bits s).toNat = x%(d*2) % 2^w := by
    rw [low,hb,Word.bits_cat,BitVec.toNat_append_eq_mul_add,hy,pow_succ,
      ← Nat.mul_assoc,Nat.mul_right_comm,Nat.add_comm,Nat.add_mul_mod_self_right]
  have hb' : ((a.pin (w+1)).word.bits s).toNat = (decide (d ≤ x%(d*2))).toNat :=
    (BitVec.toNat_ofBool _).trans (congrArg Bool.toNat take)
  refine Eq.trans ?_ (congrArg (fun z : ℕ × ℕ ↦ pairBits n z.1 z.2) (Formula.half_step x d hd))
  simp only [pairBits,Word.bits_cat]
  congr 1
  · apply BitVec.eq_of_toNat_eq
    rw [low,Word.bits_cat,BitVec.toNat_append_eq_mul_add,q',hb',BitVec.toNat_ofNat,pow_one,
      Nat.mul_comm _ 2]
    split <;> simp [*]
  · apply BitVec.eq_of_toNat_eq
    simp only [low,Word.bits_choose,take,decide_eq_true_eq,BitVec.toNat_ofNat]
    split
    · rw [low,ht,pow_succ,show 2^w*2+x%(d*2)-d = x%(d*2)-d+2^w*2 by omega,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : x%(d*2)-d < 2^w),Nat.mul_one]
    · rw [lo,Nat.mod_eq_of_lt (by omega : x%(d*2) < 2^w),Nat.mul_zero,Nat.sub_zero]

private theorem rows_eq (a : Word C n) (hd : 0 < d) (i : ℕ)
    (ha : (a.bits r).toNat / 2^i = x) (hx : x < d*2^k) :
    (rows d a i k).bits r = pairBits n (x/d) (x%d) := by
  have top : x < 2^n := ha ▸ (Nat.div_le_self _ _).trans_lt (a.bits r).isLt
  induction k generalizing i x with
  | zero =>
    have xm : x < d := by simpa using hx
    rw [rows,Word.bits_cat,Word.bits_constant,Word.bits_slice]
    simp only [pairBits,Nat.div_eq_of_lt xm,Nat.mod_eq_of_lt xm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,ha,BitVec.toNat_ofNat]
  | succ k ih =>
    have hf : (a.bits r).toNat / 2^(i+1) = x/2 := by
      rw [pow_succ,← Nat.div_div_eq_div_mul,ha]
    have rest : x/2 < d*2^k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm 2, Nat.mul_assoc,← pow_succ])
    have e := ih (i+1) hf rest ((Nat.div_le_self _ _).trans_lt top)
    rw [rows]
    apply Word.share_eq
    intro E s v b hv hb
    rw [e] at hv
    have hq : x/2/d < 2^n := (Nat.div_le_self _ _).trans_lt ((Nat.div_le_self _ _).trans_lt top)
    have ht : x/2%d < d := Nat.mod_lt _ hd
    have hw : d < 2^(d.log2+1) := Nat.lt_log2_self
    have hbit : (b.bits s).toNat = x%2 := by
      rw [hb]
      change (BitVec.ofBool ((a.pin i).test r)).toNat = _
      rw [BitVec.toNat_ofBool,Word.test_pin,ha]
      rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> rfl
    apply update_eq hd hw
    · rw [Word.bits_slice,hv,pairBits,BitVec.extractLsb'_append_eq_left,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hq,Nat.div_div_eq_div_mul,Nat.mul_comm 2]
    · rw [Word.bits_cat,BitVec.toNat_append_eq_mul_add,hbit,pow_one,low,Word.bits_slice,
        hv,pairBits,BitVec.extractLsb'_append_eq_right,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt ((Nat.div_le_self _ _).trans_lt top)),
        Nat.mod_eq_of_lt (ht.trans hw),Nat.mul_comm d 2,Nat.mod_mul,Nat.mul_comm _ 2,Nat.add_comm]

theorem divide_eq (a : Word C n) (hd : 0 < d) (he : (a.bits r).toNat = x)
    (hx : x < d*2^k) : (divide d a k).bits r = pairBits n (x/d) (x%d) := by
  apply Word.share_eq
  intro E s b _ hb _
  apply rows_eq _ hd _ (by rw [pow_zero,Nat.div_one,hb,he])
  rcases le_total k (n-d.log2) with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h]
  have top : x < 2^n := he ▸ (a.bits r).isLt
  exact top.trans_le (calc
    2^n ≤ 2^(d.log2+(n-d.log2)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^d.log2 * 2^(n-d.log2) := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.log2_self_le hd.ne'))


private theorem pin_work (a : Word C n) (i : ℕ) :
    (a.pin i).word.net.schedule.count = a.net.schedule.count := rfl

private theorem select_work (a : Word C n) (i : ℕ) (b c : Word C w) :
    (Word.choose (a.pin i) b c).net.schedule.count =
      b.net.schedule.count + c.net.schedule.count + a.net.schedule.count + 4*w := by
  change _ + (Net.mux w).schedule.count = _
  rw [Net.mux_work]
  rfl

private theorem rows_work (a : Word C n) (ha : a.net.schedule.count = 0) (d i k : ℕ) :
    (rows d a i k).net.schedule.count =
      k * (5+(d.log2+2)*9+4*(d.log2+1)) := by
  induction k generalizing i with
  | zero => rw [rows,Word.cat_work,Word.constant_work,Word.slice_work,ha,Nat.zero_mul]
  | succ k ih =>
    rw [rows]
    simp only [Word.share_work,pin_work,ha,ih,update,trial,Word.add_work,Word.cat_work,
      Word.slice_work,Word.constant_work,Word.first_work,Word.second_work,select_work,
      Nat.zero_add,Nat.add_zero,Nat.succ_mul]

/-- Exact NAND cost, including a single copy of the dividend. Each quotient
bit costs a linear number of gates in the bit length of the divisor. -/
theorem divide_work (d : ℕ) (a : Word C n) (k : ℕ) :
    (divide d a k).net.schedule.count = a.net.schedule.count +
      min k (n-d.log2) * (5+(d.log2+2)*9+4*(d.log2+1)) := by
  rw [divide,Word.share_work,Word.constant_work,rows_work _ rfl,Nat.add_zero]

def quotient (d : ℕ) (a : Word C n) := (divide d a n).slice n n

theorem quotient_eq (a : Word C n) (hd : 0 < d) (r : C.Input) :
    ((quotient d a).bits r).toNat = (a.bits r).toNat / d := by
  have hx := (a.bits r).isLt
  have hu : (a.bits r).toNat < d*2^n :=
    hx.trans_le (Nat.le_mul_of_pos_left _ hd)
  rw [quotient, Word.bits_slice, divide_eq a hd rfl hu, pairBits,
    BitVec.extractLsb'_append_eq_left, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt hx)]

def remainder (d : ℕ) (a : Word C n) := (divide d a n).slice 0 n

theorem remainder_eq (a : Word C n) (hd : 0 < d) (r : C.Input) :
    ((remainder d a).bits r).toNat = (a.bits r).toNat % d := by
  have hx := (a.bits r).isLt
  have hu : (a.bits r).toNat < d*2^n :=
    hx.trans_le (Nat.le_mul_of_pos_left _ hd)
  rw [remainder, Word.bits_slice, divide_eq a hd rfl hu, pairBits,
    BitVec.extractLsb'_append_eq_right, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt hx)]

end SigabaNeo.Fixed.Unsigned.PublicDivision
