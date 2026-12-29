import SigabaNeoStd.Circuit.Direct.Routing
import SigabaNeoStd.Circuit.Direct.Parser

/-! Correctness of dynamic padding and the zero-filling barrel shifter.
Only the count and the shifts depend on data. Routing depends on public widths. -/
namespace SigabaNeo.Circuit.Direct.Block
set_option autoImplicit false

theorem bind_run (n : Nat) (a b : Block) (x : Bus) :
    (bind n a b).run x = b.run (append n (a.run x) x) := by
  rw [bind,seq_run,pair_run,wire_id]

theorem band_bit (a b : Block) (x : Bus) :
    (band a b).run x 0 = (a.run x 0 && b.run x 0) := by
  change (!(!(a.run x 0 && b.run x 0) && !(a.run x 0 && b.run x 0))) = _
  simp

theorem bor_bit (a b : Block) (x : Bus) :
    (bor a b).run x 0 = (a.run x 0 || b.run x 0) := by
  change (!(!(a.run x 0 && a.run x 0) && !(b.run x 0 && b.run x 0))) = _
  simp

theorem inv_bit (a : Block) (x : Bus) : (inv a).run x 0 = !a.run x 0 := by
  change (!(a.run x 0 && a.run x 0)) = _
  simp

theorem batch_one {n j : Nat} (r : Nat → Route) (b : Block) (x : Bus) (hj : j < n) :
    (batch n 1 r b).run x j = b.run (Pin.read x ∘ r j) 0 := by
  simpa only [Nat.mul_one,Nat.add_zero] using batch_at r b x j hj 0 (by decide : 0 < 1)

theorem lt_bit {w a b : Nat} (x : Bus) (ha : a < 2^w) (hb : b < 2^w)
    (xa : ∀ i < w, x i = a.testBit i) (xb : ∀ i < w, x (w+i) = b.testBit i) :
    (lt w).run x 0 = decide (a < b) := by
  rw [lt_exact (BitVec.ofNat w a) (BitVec.ofNat w b) x]
  · simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · intro i
    simp [xa _ i.isLt, BitVec.getLsbD, Nat.mod_eq_of_lt ha]
  · intro i
    simp [xb _ i.isLt, BitVec.getLsbD, Nat.mod_eq_of_lt hb]

theorem pad_bit {n w l : Nat} (x : Bus) (hn : n ≤ 2^w) (hl : l < 2^w)
    (h : ∀ i < w, x (n+i) = l.testBit i) (i : Nat) (hi : i < n) :
    (pad n w).run x i = if i < l then x i else false := by
  rw [pad,batch_one _ _ _ hi,band_bit,seq_run,lt_bit _ (Nat.lt_of_lt_of_le hi hn) hl]
  · simp only [wire_run,Function.comp_apply,append_left (by decide : 0 < 1),pins,Pin.read,
      Nat.add_zero]
    by_cases hil : i < l <;> simp [hil]
  · intro j hj
    simp [wire_run,append,show ¬ 1+j<1 by omega,hj,literal,Pin.read]
  · intro j hj
    simp [wire_run,append,show ¬ 1+(w+j)<1 by omega,show ¬ w+j<w by omega,pins,Pin.read,h j hj]

theorem padded_bit {n w l : Nat} (x : Bus) (hl : l < 2^w)
    (h : ∀ i < w, x (n+i) = l.testBit i) (i : Nat) (hi : i < n) :
    (padded n w).run x i = if i < l then x i else false := by
  let d := max w (n.log2+1)
  have hn : n ≤ 2^d := Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hd : l < 2^d := Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  rw [padded,via_run,pad_bit _ hn hd _ i hi]
  · simp [append_left (show i < n+w by omega),pins,Pin.read]
  intro j hj
  by_cases hjw : j < w
  · simp [append_left (show n+j < n+w by omega),pins,Pin.read,h j hjw]
  · simp [append,show ¬ n+j<n+w by omega,literal,Pin.read,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (by omega : w ≤ j)))]

private theorem shift_aux {n a : Nat} (w : Nat) (x : Bus)
    (h : ∀ j < w, x (n+j) = a.testBit j) (i : Nat) (hi : i < n) :
    (shiftRight n w).run x i = if i+a%2^w < n then x (i+a%2^w) else false := by
  induction w generalizing i with
  | zero => simp [shiftRight,wire_id,Nat.mod_one,hi]
  | succ w ih =>
    let y := (shiftRight n w).run x
    let z := append n y x
    let r := append 1 (pins (2*n+w)) (append n
      (fun j => if j+2^w<n then .input (j+2^w) else .lit false) (pins 0))
    have first : (Pin.read z ∘ r) 0 = a.testBit w := by
      change append n y x (2*n+w+0) = _
      rw [show 2*n+w+0=n+(n+w) by omega,append_right,h _ (by omega)]
    have left : (Pin.read z ∘ r) (1+i) =
        if i+2^w<n then y (i+2^w) else false := by
      simp only [Function.comp_apply,r,append_right,append_left hi]
      split
      · rename_i ht
        exact append_left ht
      · rfl
    have right : (Pin.read z ∘ r) (1+n+i) = y i := by
      rw [Nat.add_assoc,Function.comp_apply]
      simp only [r,append_right,pins,Pin.read,Nat.zero_add,z,append_left hi]
    rw [shiftRight,bind_run,via_run,mux_bit _ _ hi]
    change (if (Pin.read z ∘ r) 0 then (Pin.read z ∘ r) (1+i) else
      (Pin.read z ∘ r) (1+n+i)) = _
    rw [first,left,right,Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
    have step := ih (fun j hj => h j (by omega))
    by_cases hb : a / 2^w % 2 = 1
    · simp only [hb,decide_true,↓reduceIte,Nat.mul_one]
      rw [show i + (a%2^w+2^w) = (i+2^w)+a%2^w by omega]
      split
      · exact step _ (by assumption)
      · rw [ite_eq_right (by omega)]
    · have hz : a / 2^w % 2 = 0 := by omega
      simp only [hz,reduceCtorEq,decide_false,↓reduceIte,Nat.mul_zero,Nat.add_zero]
      exact step i hi

theorem shift_bit {n w a : Nat} (x : Bus) (ha : a < 2^w)
    (h : ∀ j < w, x (n+j) = a.testBit j) (i : Nat) (hi : i < n) :
    (shiftRight n w).run x i = if i+a < n then x (i+a) else false := by
  simpa only [Nat.mod_eq_of_lt ha] using shift_aux w x h i hi

end SigabaNeo.Circuit.Direct.Block
