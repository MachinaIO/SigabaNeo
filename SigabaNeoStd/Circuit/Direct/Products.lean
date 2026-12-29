import SigabaNeoStd.Circuit.Direct.Arithmetic
import SigabaNeoStd.Circuit.Direct.Words

/-! Products and reductions on contiguous buses. -/
namespace SigabaNeo.Circuit.Direct.Block
set_option autoImplicit false
variable {w n : Nat}

theorem mul_low (a b : Nat) (x : Bus)
    (ha : ∀ i < w, x i = a.testBit i) (hb : ∀ i < w, x (w+i) = b.testBit i)
    (i : Nat) (hi : i < w) : (mul w w).run x i = (a*b).testBit i := by
  rw [mul_exact w (BitVec.ofNat w a) (BitVec.ofNat w b) x
    (by intro j hj; simp [ha j hj,BitVec.getLsbD,Nat.testBit_mod_two_pow,hj])
    (by intro j hj; simp [hb j hj,BitVec.getLsbD,Nat.testBit_mod_two_pow,hj]) _ hi]
  have eq := congrArg (fun k : Nat => k.testBit i) (Nat.mul_mod a b (2^w))
  simp only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] at eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,← eq]

theorem dot_bit (a b : Nat → Nat) (x : Bus)
    (ha : ∀ j < n, ∀ i < w, x (j*w+i) = (a j).testBit i)
    (hb : ∀ j < n, ∀ i < w, x ((n+j)*w+i) = (b j).testBit i)
    (i : Nat) (hi : i < w) :
    (dot n w).run x i = ((List.range n).map fun j => a j * b j).sum.testBit i := by
  let route := fun j => append w (pins (j*w)) (pins ((n+j)*w))
  let body := binary w (add w) (wire 0) (seq (wire w) (mul w w))
  let step := fun (s : Signals) (j : Nat) => body.evaluate (append w s.read (Pin.read x ∘ route j))
  let acc := fun t => (List.range t).foldl step ((constant 0).evaluate x)
  have inv (t : Nat) (ht : t ≤ n) (l : Nat) (hl : l < w) :
      (acc t).read l = ((List.range t).map fun j => a j * b j).sum.testBit l := by
    induction t generalizing l with
    | zero => simp [acc,constant,literal,evaluate,Pin.read]
    | succ t ih =>
      have e : acc (t+1) = step (acc t) t := by simp [acc,List.range_succ,List.foldl_append]
      rw [e,List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
      let y := append w (acc t).read (Pin.read x ∘ route t)
      let v := fun j => y (w+j)
      change (add w).run (append w ((wire 0).run y) ((mul w w).run v)) l = _
      refine add_low _ _ _ ?_ ?_ _ hl
      · intro j hj
        simpa [y,wire,run,evaluate,pins,Pin.read,append,hj] using ih (by omega) j hj
      intro j hj
      rw [append,ite_eq_right (by omega),Nat.add_sub_cancel_left]
      refine mul_low (a t) (b t) v ?_ ?_ j hj
      · intro r hr
        simp [v,y,route,append,pins,Pin.read,hr,show ¬ w+r < w by omega,ha t ht r hr]
      · intro r hr
        simp [v,y,route,append,pins,Pin.read,show ¬ w+(w+r) < w by omega,
          show ¬ w+r < w by omega,hb t ht r hr]
  exact inv n (Nat.le_refl _) i hi

theorem decrypt_bit (a b : Nat → Nat) (v : Nat) (x : Bus)
    (ha : ∀ j < n, ∀ i < w, x (j*w+i) = (a j).testBit i)
    (hb : ∀ j < n, ∀ i < w, x ((n+j)*w+i) = (b j).testBit i)
    (hv : ∀ i < w, x (2*n*w+i) = v.testBit i) (hvw : v < 2^w) :
    (decrypt n w).run x 0 =
      ((v + (2^w - ((List.range n).map fun j => a j * b j).sum % 2^w) + 2^w/4) % 2^w).testBit (w-1) := by
  by_cases h : w = 0
  · subst w
    simp [decrypt,constant,run,evaluate,Pin.read,literal,Nat.mod_one]
  have hi : w-1 < w := by omega
  let d := ((List.range n).map fun j => a j * b j).sum % 2^w
  have hd : d < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)
  let s := binary w (sub w) (wire (2*n*w)) (dot n w)
  have hs : s.run x = (v+(2^w-d)).testBit := by
    change (sub w).run (append w ((wire (2*n*w)).run x) ((dot n w).run x)) = _
    rw [sub_exact (BitVec.ofNat w v) (BitVec.ofNat w d) _
      (by intro j; simp [wire,run,evaluate,pins,Pin.read,append,j.isLt,hv j j.isLt,
                         BitVec.getLsbD,Nat.mod_eq_of_lt hvw])
      (by intro j; simp [append,show ¬ w+j.val < w by omega,BitVec.getLsbD,Nat.mod_eq_of_lt hd,dot_bit a b x ha hb _ j.isLt]
          simp [d,Nat.testBit_mod_two_pow,j.isLt])]
    simp [Nat.mod_eq_of_lt hvw,Nat.mod_eq_of_lt hd,show v+2^w-d = v+(2^w-d) by omega]
  rw [decrypt,ite_eq_right h,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  change (add w).run (append w (s.run x) (Nat.testBit (2^w/4))) (w-1+0) = _
  rw [hs,Nat.add_zero]
  exact add_low _ _ _ (fun j hj => by simp [append,hj,d])
    (fun j _ => by simp [append,show ¬ w+j < w by omega]) _ hi

end SigabaNeo.Circuit.Direct.Block
