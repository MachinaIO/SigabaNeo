import SigabaNeoStd.Circuit.Direct.Facts

/-! Direct modular word arithmetic. Addition permits the redundant
residue q as long as one correction suffices. This is also the range
needed by the end-around carry multiplier for a Mersenne modulus. -/
namespace SigabaNeo.Circuit.Direct.Block
set_option autoImplicit false
variable {w a b q : Nat} {x : Bus}

def Holds (x : Bus) (off w a : Nat) := ∀ i < w, x (off+i) = a.testBit i

theorem full_add (ha : a < 2^w) (hb : b < 2^w) (xa : Holds x 0 w a) (xb : Holds x w w b) :
    (add w).run x = (a+b).testBit := by
  rw [add_exact (BitVec.ofNat w a) (BitVec.ofNat w b) x
    (by intro j; simpa [BitVec.getLsbD,Nat.mod_eq_of_lt ha] using xa j j.isLt)
    (by intro j; simpa [BitVec.getLsbD,Nat.mod_eq_of_lt hb] using xb j j.isLt)]
  simp [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

theorem full_sub (ha : a < 2^w) (hb : b < 2^w) (xa : Holds x 0 w a) (xb : Holds x w w b) :
    (sub w).run x = (a+2^w-b).testBit := by
  rw [sub_exact (BitVec.ofNat w a) (BitVec.ofNat w b) x
    (by intro j; simpa [BitVec.getLsbD,Nat.mod_eq_of_lt ha] using xa j j.isLt)
    (by intro j; simpa [BitVec.getLsbD,Nat.mod_eq_of_lt hb] using xb j j.isLt)]
  simp [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

theorem full_mul (ha : a < 2^w) (hb : b < 2^w) (xa : Holds x 0 w a) (xb : Holds x w w b)
    (i : Nat) (hi : i < 2*w) : (mul w (2*w)).run x i = (a*b).testBit i := by
  rw [mul_exact _ (BitVec.ofNat w a) (BitVec.ofNat w b) x
    (by intro j hj; simpa [BitVec.getLsbD,Nat.mod_eq_of_lt ha] using xa j hj)
    (by intro j hj; simpa [BitVec.getLsbD,Nat.mod_eq_of_lt hb] using xb j hj) i hi]
  simp [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

theorem addMod_bit (ha : a < 2^w) (hb : b < 2^w) (hq : q < 2^w) (le : a+b < 2*q)
    (xa : Holds x 0 w a) (xb : Holds x w w b) (xq : Holds x (2*w) w q)
    (i : Nat) (hi : i < w) : (addMod w).run x i = ((a+b)%q).testBit i := by
  have hs : a+b < 2^(w+1) := by rw [Nat.pow_succ];omega
  have ht : q < 2^(w+1) := by rw [Nat.pow_succ];omega
  rw [addMod,seq_run,pair_run,full_add ha hb xa xb]
  apply correct_mod _ hs ht le _ _ _ (by omega)
  · intro j hj
    rw [append_left hj]
  intro j hj
  rw [append_right,wires_run,Function.comp_apply]
  by_cases h : j < w
  · rw [append_left h]
    exact xq _ h
  rw [append,ite_eq_right h,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide) (by omega : w≤j)))]
  simp [literal,Pin.read]

theorem subMod_bit (ha : a < q) (hb : b < q) (hq : q < 2^w)
    (xa : Holds x 0 w a) (xb : Holds x w w b) (xq : Holds x (2*w) w q)
    (i : Nat) (hi : i < w) : (subMod w).run x i = ((a+q-b)%q).testBit i := by
  let r := a+2^w-b
  let z := append (w+1) r.testBit x
  let y := (seq (pair 1 (inv (wire w)) (wire (3*w+1))) (mask w)).run z
  let c := if a < b then q else 0
  have hc : (!z w) = decide (a<b) := by
    unfold z
    rw [append_left (by omega : w < w+1)]
    by_cases h : a < b
    · rw [Nat.testBit_lt_two_pow (by unfold r; omega : r < 2^w),decide_eq_true h];rfl
    · rw [show r=2^w+(a-b) by unfold r;omega,Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow (by omega : a-b < 2^w),decide_eq_false h];rfl
  have hy (j : Nat) (hj : j < w) : y j = c.testBit j := by
    unfold y
    rw [seq_run,pair_run,mask_bit _ _ hj,append_left (by decide : 0<1),inv_bit,
      wire_at,Nat.add_zero,hc,append_right,wire_at,show 3*w+1+j=w+1+(2*w+j) by omega]
    unfold z
    rw [append_right,xq _ hj]
    by_cases h : a < b <;> simp [c,h]
  rw [subMod,bind_run,full_sub (by omega) (by omega) xa xb,seq_run,pair_run,wire_id]
  change (add w).run (append w z y) i = _
  rw [add_low r c _ (fun j hj => (append_left hj).trans (append_left (by omega : j < w+1)))
      (fun j hj => (append_right _ _).trans (hy j hj)) i hi]
  by_cases h : a < b
  · rw [show r+c=2^w+(a+q-b) by simp [r,c,h];omega,Nat.testBit_two_pow_add_gt hi,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show r+c=2^w+(a-b) by simp [r,c,h];omega,Nat.testBit_two_pow_add_gt hi,
      show a+q-b=a-b+q by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem mulMod_bit (ha : a < 2^w) (hb : b < 2^w) (hq : q < 2^w) (pos : 0 < q)
    (xa : Holds x 0 w a) (xb : Holds x w w b) (xq : Holds x (2*w) w q)
    (i : Nat) (hi : i < w) : (mulMod w).run x i = (a*b%q).testBit i := by
  have ht : a*b < 2^(2*w) := by
    rw [two_mul,Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  rw [mulMod,seq_run,pair_run]
  refine rem_exact _ ht hq pos ?_ ?_ i hi
  · intro j hj
    rw [append_left hj,full_mul ha hb xa xb j hj]
  intro j hj
  rw [append_right,wire_at,xq _ hj]

end SigabaNeo.Circuit.Direct.Block
