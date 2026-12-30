import SigabaNeoStd.GPU.PTX.Block.Access

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! PTX bitfield insertions and the byte permutation used in radix-four
address generation, reduced to the same integer concatenation. -/

def joinBits (n a b : ℕ) := 2^n * a + b % 2^n

theorem joinBits_test (n a b i : ℕ) :
    (joinBits n a b).testBit i = if i < n then b.testBit i else a.testBit (i-n) := by
  unfold joinBits
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity)), Nat.testBit_mod_two_pow]
  split <;> simp_all

theorem restoreBits (f : ℕ → Bool) (x n : ℕ)
    (h : ∀ i < n, f i = x.testBit i) : ofBits n f = x % 2^n := by
  induction n with
  | zero => simp [ofBits,Nat.mod_one]
  | succ n ih =>
    specialize ih fun i hi => h i (by omega)
    unfold ofBits at ih ⊢
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      h _ n.lt_succ_self, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_pow_succ]
    have := Nat.mod_lt (x / 2^n) (show 0 < 2 by decide)
    split <;> simp_all

def insertField (w : ℕ) (a b : UInt64) (c d : ℕ) : UInt64 :=
  let high := if w ≤ c+d then a.toNat else joinBits d (b.toNat / 2^(c+d)) a.toNat
  UInt64.ofNat (joinBits c high b.toNat % 2^w)

private theorem insertField_nat (w : ℕ) (hw : w ≤ 64) (a b : UInt64) (c d : ℕ) :
    ofBits w (fun i => if c ≤ i ∧ i < c+d then a.toNat.testBit (i-c)
      else b.toNat.testBit i) = (insertField w a b c d).toNat := by
  unfold insertField
  dsimp only
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity : 0 < 2^w))
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw))]
  apply restoreBits
  intro i hi
  rw [joinBits_test]
  by_cases h : i < c
  · rw [ite_eq_left h,ite_eq_right (by omega)]
  rw [ite_eq_right h]
  split
  · rename_i hcd
    split
    · rfl
    · rw [joinBits_test,ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega),joinBits_test,ite_eq_right (by omega),
      Nat.testBit_div_two_pow,show i-c-d+(c+d) = i by omega]

abbrev insert32 := insertField 32
abbrev insert64 := insertField 64

theorem bfi_ok (a b c d : UInt64) :
    (AluOp.bfi 32).apply [a.toNat,b.toNat,c.toNat,d.toNat] =
      (insert32 a b (c.toNat % 256) (d.toNat % 256)).toNat := by
  exact insertField_nat 32 (by decide) _ _ _ _

theorem bfi64_ok (a b c d : UInt64) :
    (AluOp.bfi 64).apply [a.toNat,b.toNat,c.toNat,d.toNat] =
      (insert64 a b (c.toNat % 256) (d.toNat % 256)).toNat := by
  exact insertField_nat 64 (by decide) _ _ _ _

private theorem sel (i : ℕ) (hi : i < 32) :
    (let s := 8452 / 16^(i/8) % 16
     8 * (s % 8) + (if s < 8 then i % 8 else 7)) =
    if i < 8 then 32+i else i-8 := by
  exact (show ∀ j : Fin 32,
    (let s := 8452 / 16^(j.val/8) % 16
     8 * (s % 8) + (if s < 8 then j.val % 8 else 7)) =
    if j.val < 8 then 32+j.val else j.val-8 from by decide +kernel) ⟨i,hi⟩

theorem prmt_ok (a b : UInt64) :
    AluOp.prmt.apply [a.toNat,b.toNat,8452] = (insert32 a b 8 24).toNat := by
  unfold insert32 insertField
  dsimp only
  rw [ite_eq_left (by decide : 32 ≤ 8+24)]
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (show 0 < 2^32 by decide)) (by decide : (2:ℕ)^32 < 2^64))]
  simp only [AluOp.apply]
  apply restoreBits
  intro i hi
  rw [sel i hi,joinBits_test,cat,Nat.add_comm (a.toNat % 2^32),
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)), Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow]
  by_cases h : i < 8
  · simp [h,show ¬32+i < 32 by omega,hi]
  · simp [h,show i-8 < 32 by omega]

end PtxSym.Block
