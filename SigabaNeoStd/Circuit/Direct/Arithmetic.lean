import SigabaNeoStd.Circuit.Direct.Basic

/-! Data-path theorems for arbitrary widths. The high bit of subtraction
is the no-borrow flag. Multiplication can request any number of low bits. -/
namespace SigabaNeo.Circuit.Direct.Block
set_option autoImplicit false
variable {w : Nat}

theorem mask_bit (x : Bus) (i : Nat) (hi : i < w) :
    (mask w).run x i = (x 0 && x (1+i)) := by
  simp [mask,run,evaluate,Array.getElem?_ofFn,hi,band,gate,inv,via,wire,append,pins,Pin.read]

theorem sub_scan (a b : BitVec w) (x : Bus)
    (ha : ∀ i : Fin w, x i = a.getLsbD i) (hb : ∀ i : Fin w, x (w+i) = b.getLsbD i) :
    (scanWord w true (adder false).evaluate (adder false).evaluate x).toNat =
      a.toNat + b.toNat + 1 := by
  have eq : (fun (i : Fin w) c =>
      let z := (adder false).evaluate (triple (x i) (x (w+i)) c)
      (z.read 1,z.read 0)) = fun (i : Fin w) c => BitVec.adcb (a.getLsbD i) (b.getLsbD i) c := by
    funext i c
    simp only [ha,hb]
    exact adder_spec (triple (a.getLsbD i) (b.getLsbD i) c) false
  simp only [scanWord,ite_self,eq]
  change (BitVec.cons (BitVec.adc a b true).1 (BitVec.adc a b true).2).toNat = _
  rw [BitVec.adc_spec, BitVec.toNat_cons', BitVec.carry_width, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofBool,Bool.toNat_true,
    Nat.mod_add_mod,Nat.add_mod_mod]
  have ha' := a.isLt
  have hb' := b.isLt
  by_cases h : a.toNat+b.toNat+1 ≥ 2^w
  · rw [decide_eq_true h,Bool.toNat_true,Nat.one_mul,Nat.mod_eq_sub_mod h,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [decide_eq_false h,Bool.toNat_false,Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]

theorem sub_exact (a b : BitVec w) (x : Bus)
    (ha : ∀ i : Fin w, x i = a.getLsbD i) (hb : ∀ i : Fin w, x (w+i) = b.getLsbD i) :
    (sub w).run x = (a.toNat + 2^w - b.toNat).testBit := by
  let y := (pair w (wire 0) (batch w 1 (fun i => pins (w+i)) (inv (wire 0)))).run x
  have e : (scanWord w true (adder false).evaluate (adder false).evaluate y).toNat =
      a.toNat + 2^w - b.toNat := by
    rw [sub_scan a (~~~b) y, BitVec.toNat_not]
    · have := b.isLt
      omega
    · intro i
      simp [y,run,evaluate,wire,pins,Pin.read,append,i.isLt,ha]
    · intro i
      simp [y,run,evaluate,wire,pins,Pin.read,append,i.isLt,Array.getElem?_ofFn,
        inv,via,hb]
  rw [← e]
  rfl

theorem lt_exact (a b : BitVec w) (x : Bus)
    (ha : ∀ i : Fin w, x i = a.getLsbD i) (hb : ∀ i : Fin w, x (w+i) = b.getLsbD i) :
    (lt w).run x 0 = decide (a.toNat < b.toNat) := by
  change (!((sub w).run x w && (sub w).run x w)) = _
  rw [sub_exact a b x ha hb,Bool.and_self]
  have ha' := a.isLt
  have hb' := b.isLt
  by_cases h : a.toNat < b.toNat
  · rw [decide_eq_true h,Nat.testBit_lt_two_pow (by omega)]
    rfl
  · rw [decide_eq_false h,show a.toNat + 2^w - b.toNat = 2^w + (a.toNat-b.toNat) by omega,
        Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (by omega)]
    rfl


theorem add_low (a b : Nat) (x : Bus)
    (ha : ∀ i < w, x i = a.testBit i) (hb : ∀ i < w, x (w+i) = b.testBit i)
    (i : Nat) (hi : i < w) : (add w).run x i = (a+b).testBit i := by
  rw [add_exact (BitVec.ofNat w a) (BitVec.ofNat w b) x
    (by intro j; simp [ha j j.isLt,BitVec.getLsbD,Nat.testBit_mod_two_pow,j.isLt])
    (by intro j; simp [hb j j.isLt,BitVec.getLsbD,Nat.testBit_mod_two_pow,j.isLt])]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← show
    ((a%2^w+b%2^w)%2^w).testBit i = (a%2^w+b%2^w).testBit i by
      rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]]
  rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.testBit_mod_two_pow, decide_eq_true hi,Bool.true_and]

theorem mul_exact (out : Nat) (a b : BitVec w) (x : Bus)
    (ha : ∀ i < w, x i = a.getLsbD i) (hb : ∀ i < w, x (w+i) = b.getLsbD i)
    (j : Nat) (hj : j < out) : (mul w out).run x j = (a.toNat*b.toNat).testBit j := by
  let route := fun (i : Nat) => append 1 (pins (w+i)) fun k =>
    if i ≤ k ∧ k < i+w then Pin.input (k-i) else .lit false
  let body := seq (pair out (wire 0) (seq (wire out) (mask out))) (add out)
  let step := fun (s : Signals) (i : Nat) => body.evaluate (append out s.read (Pin.read x ∘ route i))
  let acc := fun t => (List.range t).foldl step ((constant 0).evaluate x)
  have inv (t : Nat) (ht : t ≤ w) (l : Nat) (hl : l < out) :
      (acc t).read l = (a.toNat * (b.toNat % 2^t)).testBit l := by
    induction t generalizing l with
    | zero => simp [acc,constant,literal,evaluate,Pin.read,Nat.mod_one]
    | succ t ih =>
      have htw : t < w := ht
      have e : acc (t+1) = step (acc t) t := by
        simp [acc,List.range_succ,List.foldl_append]
      rw [e, Nat.mod_pow_succ, Nat.mul_add]
      let u := append out (acc t).read (Pin.read x ∘ route t)
      change (add out).run ((pair out (wire 0) (seq (wire out) (mask out))).run u) l = _
      refine add_low _ _ _ ?_ ?_ _ hl
      · intro i hi
        simpa [run,evaluate,wire,pins,append,hi,Pin.read,u] using ih (by omega) i hi
      intro i hi
      let v := fun r => u (out+r)
      change append out _ ((mask out).run v) (out+i) = _
      rw [append, ite_eq_right (by omega), Nat.add_sub_cancel_left,mask_bit v i hi]
      have h0 : v 0 = b.toNat.testBit t := by
        simpa [v,u,append,route,pins,Pin.read,BitVec.getLsbD] using hb t htw
      rw [h0]
      have htbit := Nat.testBit_eq_decide_div_mod_eq (x := b.toNat) (i := t)
      by_cases h : b.toNat / 2^t % 2 = 1
      · rw [htbit,decide_eq_true h,Bool.true_and,h,Nat.mul_one,Nat.testBit_mul_two_pow]
        by_cases ht' : t ≤ i ∧ i < t+w
        · simp [v,u,append,route,pins,Pin.read,show ¬ out + (1+i) < out by omega,ht',ha _ (show i-t < w by omega),BitVec.getLsbD]
        · have hn : ¬(t ≤ i ∧ i < t+w) := ht'
          by_cases he : t ≤ i
          · have hz : a.toNat.testBit (i-t) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [v,u,append,route,pins,Pin.read,show ¬ out + (1+i) < out by omega,he,show ¬ i < t+w by omega,hz]
          · simp [v,u,append,route,pins,Pin.read,show ¬ out + (1+i) < out by omega,he]
      · have hz : b.toNat / 2^t % 2 = 0 := by omega
        simp [htbit,hz]
  have done := inv w (Nat.le_refl _) j hj
  rw [Nat.mod_eq_of_lt b.isLt] at done
  exact done

theorem mux_bit (x : Bus) (i : Nat) (hi : i < w) :
    (mux w).run x i = if x 0 then x (1+i) else x (1+w+i) := by
  let r := append 1 (pins 0) (append 1 (pins (1+i)) (pins (1+w+i)))
  simp only [mux,run,evaluate,hi,Array.getElem?_ofFn, Nat.div_one,Nat.mod_one,
    ↓reduceDIte,Option.getD_some]
  exact choose_spec (wire 0) (wire 1) (wire 2) (Pin.read x ∘ r)

theorem correct_bit {a q : Nat} (x : Bus) (ha : a < 2^w) (hq : q < 2^w)
    (xa : ∀ i < w, x i = a.testBit i) (xq : ∀ i < w, x (w+i) = q.testBit i)
    (i : Nat) (hi : i < w) :
    (correct w).run x i = (if a < q then a else a-q).testBit i := by
  have e : (sub w).run x = (a + 2^w - q).testBit := by
    rw [sub_exact (BitVec.ofNat w a) (BitVec.ofNat w q) x
      (by intro j; simp [xa j j.isLt,BitVec.getLsbD,Nat.mod_eq_of_lt ha])
      (by intro j; simp [xq j j.isLt,BitVec.getLsbD,Nat.mod_eq_of_lt hq])]
    simp [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hq]
  let z := append (w+1) ((sub w).run x) ((wire 0).run x)
  let r := append 1 (pins w) (append w (pins 0) (pins (w+1)))
  change (mux w).run (Pin.read z ∘ r) i = _
  rw [mux_bit _ i hi]
  have h₀ : (Pin.read z ∘ r) 0 = (sub w).run x w := by simp [z,r,pins,append,Pin.read]
  have h₁ : (Pin.read z ∘ r) (1+i) = (sub w).run x i := by
    simp [z,r,pins,append,Pin.read,hi,show i < w+1 by omega]
  have h₂ : (Pin.read z ∘ r) (1+w+i) = x i := by
    simp [z,r,pins,append,Pin.read,show 1+w+i = 1+(w+i) by omega,wire,run,evaluate,
      show ¬ w+i < w by omega,show ¬ w+1+i < w+1 by omega]
  rw [h₀,h₁,h₂,e]
  by_cases h : a < q
  · rw [Nat.testBit_lt_two_pow (show a + 2^w - q < 2^w by omega)]
    simp [h,xa i hi]
  · rw [show a+2^w-q = 2^w+(a-q) by omega,Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow (show a-q < 2^w by omega)]
    have hlo : (2^w+(a-q)).testBit i = (a-q).testBit i := by
      have he : (2^w+(a-q)) % 2^w = a-q := by
        rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      simpa only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] using
        congrArg (fun t : Nat => t.testBit i) he
    simp [h,hlo]

theorem correct_mod {a q : Nat} (x : Bus) (ha : a < 2^w) (hq : q < 2^w) (bound : a < 2*q)
    (xa : ∀ i < w, x i = a.testBit i) (xq : ∀ i < w, x (w+i) = q.testBit i)
    (i : Nat) (hi : i < w) :
    (correct w).run x i = (a%q).testBit i := by
  rw [correct_bit x ha hq xa xq i hi]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

/-- After t rounds, the accumulator is the leading t bits of the numerator
reduced modulo the denominator. This holds for any nonzero denominator. -/
theorem rem_exact {n a q : Nat} (x : Bus) (ha : a < 2^n) (hq : q < 2^w) (pos : 0 < q)
    (xa : ∀ i < n, x i = a.testBit i) (xq : ∀ i < w, x (n+i) = q.testBit i)
    (i : Nat) (hi : i < w) : (rem n w).run x i = (a%q).testBit i := by
  let route := append 1 (pins w) (append w (pins 0) (append w (pins (w+1)) (literal 0)))
  let step := fun (s : Signals) (j : Nat) =>
    (via route (correct (w+1))).evaluate (append w s.read
      (Pin.read x ∘ append 1 (pins (n-1-j)) (pins n)))
  let acc := fun t => (List.range t).foldl step ((constant 0).evaluate x)
  have inv (t : Nat) (ht : t ≤ n) (l : Nat) (hl : l < w) :
      (acc t).read l = (a/2^(n-t)%q).testBit l := by
    induction t generalizing l with
    | zero => simp [acc,constant,literal,evaluate,Pin.read,Nat.div_eq_of_lt ha]
    | succ t ih =>
      let v := append w (acc t).read (Pin.read x ∘ append 1 (pins (n-1-t)) (pins n))
      let z := a/2^(n-1-t)
      have e : acc (t+1) = step (acc t) t := by
        simp [acc,List.range_succ,List.foldl_append]
      rw [e,show n-(t+1) = n-1-t by omega]
      change (correct (w+1)).run (Pin.read v ∘ route) l = (z%q).testBit l
      have bound : z%(2*q) < 2*q := Nat.mod_lt _ (by omega)
      rw [← Nat.mod_mod_of_dvd z (show q ∣ 2*q from Nat.dvd_mul_left _ _)]
      refine correct_mod _ (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ];omega) bound ?_ ?_ _ (by omega)
      · intro j hj
        rw [Nat.mod_mul]
        cases j with
        | zero =>
          have lo : z.testBit 0 = a.testBit (n-1-t) := by
            simp only [z,Nat.testBit_div_two_pow,Nat.zero_add]
          rw [Nat.testBit_zero,Nat.add_mul_mod_self_left,Nat.mod_mod,← Nat.testBit_zero,lo]
          simp [route,v,append,pins,Pin.read,xa _ (show n-1-t < n by omega)]
        | succ j =>
          have h : j < w := by omega
          rw [Nat.testBit_succ,show (z%2+2*(z/2%q))/2 = z/2%q by omega]
          have div : z/2 = a/2^(n-t) := by
            unfold z
            rw [Nat.div_div_eq_div_mul,← Nat.pow_succ,show (n-1-t).succ = n-t by omega]
          rw [div]
          simpa [v,route,append,pins,Pin.read,h] using ih (by omega) j h
      · intro j hj
        have hj' : w+1+j = 1+(w+j) := by omega
        by_cases he : j < w
        · simp [route,v,append,pins,Pin.read,hj',he,show ¬ w+j < w by omega,
            show ¬ 1+(w+j) < w by omega,show 1+(w+j)-w = 1+j by omega,xq j he]
        · have : j = w := by omega
          subst j
          simp [route,v,append,Pin.read,hj',show ¬ w+w < w by omega,
            literal,Nat.testBit_lt_two_pow hq]
  have done := inv n (Nat.le_refl _) i hi
  rw [Nat.sub_self,Nat.pow_zero,Nat.div_one] at done
  exact done

end SigabaNeo.Circuit.Direct.Block
