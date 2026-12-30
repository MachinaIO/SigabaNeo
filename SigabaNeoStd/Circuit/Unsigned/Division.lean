import SigabaNeoStd.Circuit.Unsigned.Share

/-! Restoring division by a positive word. Each bit binds the previous
quotient and remainder once. The proof uses the same integer recurrence
as bit selection in the paper language. -/
namespace SigabaNeo.Fixed.Unsigned.Word

variable {C : Context}

private def pairBits (q r : ℕ) := (BitVec.ofNat 64 q) ++ (BitVec.ofNat 64 r)

private def digit (a : Word C (64+64)) (d : U64 C) : Word C (64+64) :=
  let q := a.slice 64 64
  let r := a.slice 0 64
  let lt := r.lt d
  ((q.add q).add (choose lt (lit 0) (lit 1))).cat (choose lt r (r.sub d))

private theorem upper {a : Word C (64+64)} {x : C.Input} {q r : ℕ}
    (h : a.bits x = pairBits q r) : (a.slice 64 64).value x = UInt64.ofNat q := by
  apply UInt64.toBitVec_inj.mp
  change (a.slice 64 64).bits x = BitVec.ofNat 64 q
  rw [bits_slice,h,pairBits,BitVec.extractLsb'_append_eq_of_le (by decide),
    Nat.sub_self,BitVec.extractLsb'_eq_self]

private theorem lower {a : Word C (64+64)} {x : C.Input} {q r : ℕ}
    (h : a.bits x = pairBits q r) : (a.slice 0 64).value x = UInt64.ofNat r := by
  apply UInt64.toBitVec_inj.mp
  change (a.slice 0 64).bits x = BitVec.ofNat 64 r
  rw [bits_slice,h,pairBits,BitVec.extractLsb'_append_eq_right]

private theorem digit_bits {a : Word C (64+64)} {b : U64 C} {x : C.Input} {q r d : ℕ}
    (h : a.bits x = pairBits q r) (e : b.value x = UInt64.ofNat d)
    (hr : r < 2^64) (hd : d < 2^64) :
    (digit a b).bits x =
      pairBits (2*q + if d ≤ r then 1 else 0) (r-d*(if d ≤ r then 1 else 0)) := by
  rw [digit,bits_cat,pairBits]
  apply congrArg₂ (fun hi lo : BitVec 64 => hi ++ lo)
  · apply (UInt64.toBitVec_inj (a := ((a.slice 64 64).add (a.slice 64 64) |>.add
      (choose ((a.slice 0 64).lt b) (lit 0) (lit 1))).value x)
      (b := UInt64.ofNat (2*q + if d ≤ r then 1 else 0))).mpr
    simp only [value_add,value_choose,value_lt,decide_eq_true_eq,upper h,lower h,e,value_lit,
      UInt64.toNat_ofNat',Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hd,two_mul,UInt64.ofNat_add]
    split <;> simp [*, Nat.not_le.mpr, Nat.le_of_not_gt]
  · apply (UInt64.toBitVec_inj (a := (choose ((a.slice 0 64).lt b) (a.slice 0 64)
      ((a.slice 0 64).sub b)).value x)
      (b := UInt64.ofNat (r-d*(if d ≤ r then 1 else 0)))).mpr
    simp only [value_choose,value_lt,decide_eq_true_eq,lower h,e,value_sub,
      UInt64.toNat_ofNat',Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hd]
    by_cases lt : r < d
    · simp [lt, Nat.not_le.mpr lt]
    · simp [lt, Nat.le_of_not_gt lt, UInt64.ofNat_sub]

private def division (a d : U64 C) : ℕ → Word C (64+64)
  | 0 => (lit 0).cat a
  | n+1 =>
    let shifted := division a (d.shiftLeft 1) n
    let prev := choose (d.lt (lit (UInt64.ofNat (2^63)))) shifted ((lit 0).cat a)
    prev.share d digit

private theorem base_bits (a : U64 C) (x : C.Input) :
    ((lit 0).cat a).bits x = pairBits 0 (a.value x).toNat := by
  rw [bits_cat,pairBits,show (lit (C := C) 0).bits x = BitVec.ofNat 64 0 from
    congrArg UInt64.toBitVec (value_lit 0 x)]
  exact congrArg (fun b : BitVec 64 => BitVec.ofNat 64 0 ++ b) (congrArg UInt64.toBitVec (show UInt64.ofNat (a.value x).toNat = a.value x from UInt64.ofNat_toNat).symm)

private theorem division_bits (a : U64 C) (x : C.Input) (n : ℕ) (b : U64 C) (d : ℕ)
    (e : (b.value x).toNat = d) (hd : 0 < d) (h : (a.value x).toNat < d*2^n) :
    (division a b n).bits x = pairBits ((a.value x).toNat / d) ((a.value x).toNat % d) := by
  induction n generalizing b d with
  | zero =>
    rw [pow_zero,mul_one] at h
    rw [division,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,base_bits]
  | succ n ih =>
    let prev := choose (b.lt (lit (UInt64.ofNat (2^63)))) (division a (b.shiftLeft 1) n)
      ((lit 0).cat a)
    have prior : prev.bits x =
        pairBits ((a.value x).toNat / (d*2)) ((a.value x).toNat % (d*2)) := by
      unfold prev
      simp only [bits_choose,value_lt,value_lit,e,UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by decide : 2^63 < 2^64),decide_eq_true_eq]
      split
      · rename_i lt
        have he : ((b.shiftLeft 1).value x).toNat = d*2 := by
          rw [value_shiftLeft,e,UInt64.toNat_ofNat',Nat.shiftLeft_eq,pow_one,
            Nat.mod_eq_of_lt (by omega)]
        exact ih _ _ he (by omega) (by rwa [Nat.mul_assoc,← pow_succ'])
      · have lt : (a.value x).toNat < d*2 := lt_of_lt_of_le (a.value x).toNat_lt (by omega)
        rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,base_bits]
    have hr : (a.value x).toNat % (d*2) < 2^64 :=
      lt_of_le_of_lt (Nat.mod_le _ _) (a.value x).toNat_lt
    have ht : d < 2^64 := e ▸ (b.value x).toNat_lt
    have hb : b.value x = UInt64.ofNat d := by rw [← e,UInt64.ofNat_toNat]
    have bit := congrArg (fun z : ℕ × ℕ => pairBits z.1 z.2)
      (Formula.half_step (a.value x).toNat d hd)
    exact (digit_bits (x := ((prev.bits x,b.bits x),x))
      (a := first C (64+64) 64) (b := second C (64+64) 64) prior hb hr ht).trans bit

def divWord (a d : U64 C) : U64 C := (division a d 64).slice 64 64
def modWord (a d : U64 C) : U64 C := (division a d 64).slice 0 64

theorem value_divWord (a d : U64 C) (x : C.Input) (h : 0 < (d.value x).toNat) :
    (a.divWord d).value x = a.value x / d.value x := by
  have ht := division_bits a x 64 d _ rfl h (lt_of_lt_of_le (a.value x).toNat_lt
    (Nat.le_mul_of_pos_left _ h))
  rw [divWord,upper ht,← UInt64.toNat_div,UInt64.ofNat_toNat]

theorem value_modWord (a d : U64 C) (x : C.Input) (h : 0 < (d.value x).toNat) :
    (a.modWord d).value x = a.value x % d.value x := by
  have ht := division_bits a x 64 d _ rfl h (lt_of_lt_of_le (a.value x).toNat_lt
    (Nat.le_mul_of_pos_left _ h))
  rw [modWord,lower ht,← UInt64.toNat_mod,UInt64.ofNat_toNat]

def quotient (a : U64 C) (d : UInt64) := a.divWord (lit d)
def remainder (a : U64 C) (d : UInt64) := a.modWord (lit d)

theorem value_quotient (a : U64 C) (d : UInt64) (x : C.Input) (h : 0 < d.toNat) :
    (a.quotient d).value x = a.value x / d := by
  rw [quotient,value_divWord _ _ _ (by simpa using h),value_lit]

theorem value_remainder (a : U64 C) (d : UInt64) (x : C.Input) (h : 0 < d.toNat) :
    (a.remainder d).value x = a.value x % d := by
  rw [remainder,value_modWord _ _ _ (by simpa using h),value_lit]

end SigabaNeo.Fixed.Unsigned.Word
