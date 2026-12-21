import ExpLUT.DivisionMath

namespace ExpLUT
open Lachesis

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- Insert the low 63 bits of x above bit zero of b. -/
def divInsert (x b : Nat) := AluOp.apply (.bfi 64) [x,b,1,63]

private theorem bitsMod (x n : Nat) (f : Nat → Bool)
    (hk : ∀ j < n, f j = x.testBit j) : ofBits n f = x % 2^n := by
  induction n with
  | zero => simp [ofBits,Nat.mod_one]
  | succ n ih =>
    have ext : ofBits (n+1) f = if f n then ofBits n f + 2^n else ofBits n f := by
      simp [ofBits,List.range_succ]
    rw [ext,hk n (by omega),Nat.testBit_eq_decide_div_mod_eq,
      ih (fun j h => hk _ (by omega)),Nat.mod_pow_succ]
    split
    · rename_i h
      simp [of_decide_eq_true h]
    · rename_i h
      have hn : x / 2^n % 2 = 0 := by simp at h; omega
      simp [hn]

theorem div_insert (x b : Nat) : divInsert x b = (2*x + b%2)%B := by
  simp only [divInsert,AluOp.apply,B]
  apply bitsMod
  intro j hj
  cases j with
  | zero =>
    simp only [Nat.testBit_zero]
    simp
  | succ j =>
    rw [ite_eq_left (by omega),Nat.testBit_succ,show (2*x+b%2)/2 = x by omega]
    rfl

def divPackLow (x : Nat) (b1 b2 b3 b4 : Bool) :=
  let q1 := divInsert (x%B) (sel 1 0 b1.toNat)
  let q2 := divInsert q1 (sel 1 0 b2.toNat)
  let q3 := divInsert q2 (sel 1 0 b3.toNat)
  divInsert q3 (sel 1 0 b4.toNat)

/-- The first incoming bit uses an OR with the shifted high word.
The remaining three move into place via the inlined BFI instructions. -/
def divPackHigh (x : Nat) :=
  let l := x%B
  let q1 := AluOp.apply (.or 64) [shr l 63,shl (x/B) 1]
  let q2 := divInsert q1 (AluOp.apply (.and 64) [shr l 62,1])
  let q3 := divInsert q2 (AluOp.apply (.and 64) [shr l 61,1])
  divInsert q3 (AluOp.apply (.and 64) [shr l 60,1])

def divPackError (x : Nat) (err : Bool) :=
  let top := fun j => AluOp.apply (.cvt 32 64 false) [shr (x/B) j]
  let b := fun j => AluOp.apply (.and 32) [top j,1]
  let q1 := AluOp.apply (.or 32) [sel 1 0 err.toNat,top 63]
  let q2 := AluOp.apply (.or 32) [b 62,q1]
  let q3 := AluOp.apply (.or 32) [b 61,q2]
  AluOp.apply (.or 32) [b 60,q3]

private def digit (x i : Nat) := x / 2^i % 2

private theorem bitNext {x y : Nat} {b : Bool}
    (h : y = (2*x+b.toNat)%(B*B)) (j : Nat) (hj : j < 127) :
    digit y (j+1) = digit x j := by
  have hd : 2^(j+1) * 2 ∣ B*B := by
    rw [← pow_succ,B,← pow_add]
    exact pow_dvd_pow _ (by omega)
  have half : (2*x+b.toNat)/2 = x := by cases b <;> simp; omega
  rw [digit,digit,h,← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self,pow_succ',← Nat.div_div_eq_div_mul,half]

private theorem outLo {x y : Nat} {b : Bool}
    (h : y = (2*x+b.toNat)%(B*B)) :
    divInsert (x%B) (sel 1 0 b.toNat) = y%B := by
  have hb : sel 1 0 b.toNat % 2 = b.toNat := by cases b <;> rfl
  rw [div_insert,hb,h,Nat.mod_mul_right_mod]
  exact ((Nat.mod_modEq x B).mul_left 2).add_right _

private theorem outHi {x y : Nat} {b : Bool}
    (h : y = (2*x+b.toNat)%(B*B)) :
    divInsert (x/B) (digit x 63) = y/B := by
  rw [div_insert,digit,Nat.mod_mod,h,Nat.mod_mul_right_div_self]
  have hh : (2*x+b.toNat)/B = 2*(x/B) + x/2^63%2 := by
    unfold B
    cases b <;> simp <;> omega
  rw [hh]

private theorem outErr {x : Nat} (hx : x < B*B) :
    digit x 127 = (decide (B*B ≤ 2*x)).toNat := by
  by_cases h : B*B ≤ 2*x
  · rw [decide_eq_true h,Bool.toNat_true,digit]
    unfold B at *
    omega
  · rw [decide_eq_false h,Bool.toNat_false,digit]
    unfold B at *
    omega

private theorem initialShift (x : Nat) :
    AluOp.apply (.or 64) [shr (x%B) 63,shl (x/B) 1] = divInsert (x/B) (digit x 63) := by
  have h : shr (x%B) 63 = digit x 63 := by
    change (x%B%B) >>> 63 = _
    rw [Nat.shiftRight_eq_div_pow,digit]
    unfold B
    omega
  have hb : digit x 63 < 2^1 := Nat.mod_lt _ (by decide)
  rw [h,div_insert,Nat.mod_eq_of_lt (show digit x 63 < 2 from hb)]
  change (digit x 63 ||| (((x/B) <<< 1)%B))%B = (2^1*(x/B)+digit x 63)%B
  rw [Nat.or_comm,Nat.shiftLeft_eq,Nat.mul_comm,Nat.two_pow_add_eq_or_of_lt hb]
  simp only [B,Nat.or_mod_two_pow,Nat.mod_mod]

private theorem highDigits (x : Nat) :
    AluOp.apply (.and 64) [shr (x%B) 62,1] = digit x 62 ∧
    AluOp.apply (.and 64) [shr (x%B) 61,1] = digit x 61 ∧
    AluOp.apply (.and 64) [shr (x%B) 60,1] = digit x 60 := by
  simp only [shr,AluOp.apply,Bool.false_eq_true,ite_false,Nat.and_one_is_mod,
    Nat.shiftRight_eq_div_pow,digit,B,
    show Nat.min (62%2^32) 64 = 62 by rfl,
    show Nat.min (61%2^32) 64 = 61 by rfl,
    show Nat.min (60%2^32) 64 = 60 by rfl]
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem errorDigits {x : Nat} (hx : x < B*B) :
    AluOp.apply (.cvt 32 64 false) [shr (x/B) 63] = digit x 127 ∧
    AluOp.apply (.and 32) [AluOp.apply (.cvt 32 64 false) [shr (x/B) 62],1] = digit x 126 ∧
    AluOp.apply (.and 32) [AluOp.apply (.cvt 32 64 false) [shr (x/B) 61],1] = digit x 125 ∧
    AluOp.apply (.and 32) [AluOp.apply (.cvt 32 64 false) [shr (x/B) 60],1] = digit x 124 := by
  simp only [shr,AluOp.apply,Bool.false_eq_true,ite_false,Nat.and_one_is_mod,
    Nat.shiftRight_eq_div_pow,digit,B,
    show Nat.min (63%2^32) 64 = 63 by rfl,
    show Nat.min (62%2^32) 64 = 62 by rfl,
    show Nat.min (61%2^32) 64 = 61 by rfl,
    show Nat.min (60%2^32) 64 = 60 by rfl]
  unfold B at hx
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem errorOr (p q : Bool) :
    AluOp.apply (.or 32) [q.toNat,p.toNat] = (p || q).toNat := by
  cases p <;> cases q <;> rfl

private theorem errorStart (p q : Bool) :
    AluOp.apply (.or 32) [sel 1 0 p.toNat,q.toNat] = (p || q).toNat := by
  cases p <;> cases q <;> rfl

/-- PTX registers 17, 18, 127 and 14 at the end of the four-way
unrolled division block. All four discarded bits feed the sticky error. -/
theorem div_pack {s0 s1 s2 s3 s4 : QDivState} {b1 b2 b3 b4 : Bool}
    (hx : s0.out < B*B)
    (o1 : s1.out = (2*s0.out+b1.toNat)%(B*B))
    (o2 : s2.out = (2*s1.out+b2.toNat)%(B*B))
    (o3 : s3.out = (2*s2.out+b3.toNat)%(B*B))
    (o4 : s4.out = (2*s3.out+b4.toNat)%(B*B))
    (e1 : s1.err = (s0.err || decide (B*B ≤ 2*s0.out)))
    (e2 : s2.err = (s1.err || decide (B*B ≤ 2*s1.out)))
    (e3 : s3.err = (s2.err || decide (B*B ≤ 2*s2.out)))
    (e4 : s4.err = (s3.err || decide (B*B ≤ 2*s3.out))) :
    divPackLow s0.out b1 b2 b3 b4 = s4.out%B ∧ divPackHigh s0.out = s4.out/B ∧
    divPackError s0.out s0.err = s4.err.toNat ∧
    AluOp.apply (.setp .ne 32 true) [divPackError s0.out s0.err,0] = s4.err.toNat := by
  refine ⟨?_,?_,?_⟩
  · rw [divPackLow,outLo o1,outLo o2,outLo o3,outLo o4]
  · obtain ⟨d1,d2,d3⟩ := highDigits s0.out
    rw [divPackHigh,initialShift,outHi o1,d1,d2,d3,
      ← bitNext o1 62 (by decide),outHi o2,
      ← bitNext o1 61 (by decide),← bitNext o2 62 (by decide),outHi o3,
      ← bitNext o1 60 (by decide),← bitNext o2 61 (by decide),← bitNext o3 62 (by decide),outHi o4]
  have hx1 : s1.out < B*B := by rw [o1]; exact Nat.mod_lt _ (by decide)
  have hx2 : s2.out < B*B := by rw [o2]; exact Nat.mod_lt _ (by decide)
  have hx3 : s3.out < B*B := by rw [o3]; exact Nat.mod_lt _ (by decide)
  have he : divPackError s0.out s0.err = s4.err.toNat := by
    obtain ⟨d0,d1,d2,d3⟩ := errorDigits hx
    simp only [divPackError,d0,d1,d2,d3]
    rw [outErr hx,errorStart,← e1,
      ← bitNext o1 126 (by decide),outErr hx1,errorOr,← e2,
      ← bitNext o1 125 (by decide),← bitNext o2 126 (by decide),outErr hx2,errorOr,← e3,
      ← bitNext o1 124 (by decide),← bitNext o2 125 (by decide),← bitNext o3 126 (by decide),
      outErr hx3,errorOr,← e4]
  refine ⟨he,?_⟩
  rw [he]
  cases s4.err <;> rfl

#print axioms div_insert
#print axioms div_pack
end ExpLUT
