import SigabaNeoStd.Circuit.Direct.Products

/-! Word-by-word correctness of the row and column products, including
the bit mask used for encryption. Inputs are little-endian wires. -/
namespace SigabaNeo.Circuit.Direct.Block
set_option autoImplicit false
variable {m n w : Nat}

theorem batch_at (r : Nat → Route) (a : Block) (x : Bus)
    (j : Nat) (hj : j < n) (i : Nat) (hi : i < w) :
    (batch n w r a).run x (j*w+i) = a.run (Pin.read x ∘ r j) i := by
  have hd : (j*w+i)/w = j := by
    rw [Nat.mul_comm j w,Nat.mul_add_div (by omega : 0 < w),Nat.div_eq_of_lt hi,Nat.add_zero]
  have hm : (j*w+i)%w = i := by rw [Nat.mul_comm j w,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  simp [run,evaluate,hd,hm,show w ≠ 0 by omega,Array.getElem?_ofFn,hj]

theorem bitDot_bit (a : Nat → Nat) (b : Nat → Bool) (x : Bus)
    (ha : ∀ j < n, ∀ i < w, x (j*w+i) = (a j).testBit i)
    (hb : ∀ j < n, x (n*w+j) = b j)
    (i : Nat) (hi : i < w) :
    (bitDot n w).run x i = ((List.range n).map fun j => (b j).toNat * a j).sum.testBit i := by
  let route := fun j => append 1 (pins (n*w+j)) (pins (j*w))
  let body := binary w (add w) (wire 0) (seq (wire w) (mask w))
  let step := fun (s : Signals) (j : Nat) => body.evaluate (append w s.read (Pin.read x ∘ route j))
  let acc := fun t => (List.range t).foldl step ((constant 0).evaluate x)
  have inv (t : Nat) (ht : t ≤ n) (l : Nat) (hl : l < w) :
      (acc t).read l = ((List.range t).map fun j => (b j).toNat * a j).sum.testBit l := by
    induction t generalizing l with
    | zero => simp [acc,constant,literal,evaluate,Pin.read]
    | succ t ih =>
      have e : acc (t+1) = step (acc t) t := by simp [acc,List.range_succ,List.foldl_append]
      rw [e,List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
      let y := append w (acc t).read (Pin.read x ∘ route t)
      let v := fun j => y (w+j)
      change (add w).run (append w ((wire 0).run y) ((mask w).run v)) l = _
      refine add_low _ _ _ ?_ ?_ _ hl
      · intro j hj
        simpa [y,wire,run,evaluate,pins,Pin.read,append,hj] using ih (by omega) j hj
      intro j hj
      rw [append,ite_eq_right (by omega),Nat.add_sub_cancel_left,mask_bit v j hj]
      have h₀ : v 0 = b t := by simpa [v,y,append,route,pins,Pin.read] using hb t ht
      have h₁ : v (1+j) = (a t).testBit j := by
        simp [v,y,append,route,pins,Pin.read,show ¬ w+(1+j)<w by omega,
          ha t ht j hj]
      rw [h₀,h₁]
      cases b t <;> simp
  exact inv n (Nat.le_refl _) i hi

theorem matVec_bit (a : Nat → Nat → Nat) (s e : Nat → Nat) (x : Bus)
    (ha : ∀ j < m, ∀ k < n, ∀ i < w, x ((j*n+k)*w+i) = (a j k).testBit i)
    (hs : ∀ k < n, ∀ i < w, x ((m*n+k)*w+i) = (s k).testBit i)
    (he : ∀ j < m, ∀ i < w, x ((m*n+n+j)*w+i) = (e j).testBit i)
    (j : Nat) (hj : j < m) (i : Nat) (hi : i < w) :
    (matVec m n w).run x (j*w+i) =
      (e j + ((List.range n).map fun k => a j k * s k).sum).testBit i := by
  rw [matVec,batch_at _ _ _ j hj i hi]
  let y := Pin.read x ∘ append w (pins ((m*n+n+j)*w))
    (append (n*w) (pins (j*n*w)) (pins (m*n*w)))
  let v := fun k => y (w+k)
  change (add w).run (append w ((wire 0).run y) ((dot n w).run v)) i = _
  refine add_low _ _ _ ?_ ?_ _ hi
  · intro l hl
    simp [y,wire,run,evaluate,Pin.read,pins,append,hl,he j hj l hl]
  intro l hl
  rw [append,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  refine dot_bit (a j) s v ?_ ?_ l hl
  · intro k hk b hb
    have h := Nat.mul_le_mul_right w hk
    rw [Nat.succ_mul] at h
    simpa [v,y,pins,append,Pin.read,show ¬ w+(k*w+b)<w by omega,
      show k*w+b<n*w by omega,Nat.add_mul,Nat.add_assoc] using ha j hj k hk b hb
  · intro k hk b hb
    rw [Nat.add_mul,Nat.add_assoc]
    simpa [v,y,pins,append,Pin.read,show ¬ w+(n*w+(k*w+b))<w by omega,
      show ¬ n*w+(k*w+b)<n*w by omega,Nat.add_mul,Nat.add_assoc] using hs k hk b hb

theorem tMatVec_bit (a : Nat → Nat → Nat) (r : Nat → Bool) (x : Bus)
    (ha : ∀ j < m, ∀ k < n, ∀ i < w, x ((j*n+k)*w+i) = (a j k).testBit i)
    (hr : ∀ j < m, x (m*n*w+j) = r j)
    (k : Nat) (hk : k < n) (i : Nat) (hi : i < w) :
    (tMatVec m n w).run x (k*w+i) =
      ((List.range m).map fun j => (r j).toNat * a j k).sum.testBit i := by
  rw [tMatVec,batch_at _ _ _ k hk i hi]
  refine bitDot_bit (fun j => a j k) r _ ?_ ?_ i hi
  · intro j hj b hb
    have h := Nat.mul_le_mul_right w hj
    rw [Nat.succ_mul] at h
    have hd : (j*w+b)/w = j := by
      rw [Nat.mul_comm j w,Nat.mul_add_div (by omega : 0 < w),Nat.div_eq_of_lt hb,Nat.add_zero]
    have hm : (j*w+b)%w = b := by rw [Nat.mul_comm j w,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
    simp [Pin.read,append,show j*w+b<m*w by omega,hd,hm,ha j hj k hk b hb]
  · intro j hj
    simp [Pin.read,append,pins,show ¬ m*w+j<m*w by omega,hr j hj]

theorem maskDot_bit (b : Nat → Nat) (r : Nat → Bool) (mu : Bool) (x : Bus)
    (hb : ∀ j < m, ∀ i < w, x (j*w+i) = (b j).testBit i)
    (hr : ∀ j < m, x (m*w+j) = r j) (hu : x (m*w+m) = mu)
    (i : Nat) (hi : i < w) :
    (maskDot m w).run x i = (((List.range m).map fun j => (r j).toNat * b j).sum +
      mu.toNat * (2^w/2)).testBit i := by
  unfold maskDot binary
  let high := wires fun j => if j+1 = w then .input (m*w+m) else .lit false
  change (add w).run (append w ((bitDot m w).run x) (high.run x)) i = _
  refine add_low _ _ _ ?_ ?_ _ hi
  · intro j hj
    rw [append,ite_eq_left hj]
    exact bitDot_bit b r x hb hr j hj
  · intro j hj
    rw [append,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    have e : 2^w/2 = 2^(w-1) := by
      cases w with
      | zero => omega
      | succ w => rw [Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]; rfl
    rw [e]
    by_cases t : j+1 = w
    · cases mu <;> simp [high,run,evaluate,t,Pin.read,hu,show w-1=j by omega]
    · cases mu <;> simp [high,run,evaluate,t,Pin.read,show w-1≠j by omega]

end SigabaNeo.Circuit.Direct.Block
