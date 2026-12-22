import ExpLUT.Arithmetic
namespace ExpLUT
open Lachesis

/-- The loop used by SlotsNTT, with the pass count made explicit. -/
def reverseLoop : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | e+1, i, r => reverseLoop e (i/2) (2*r+i%2)

def sourceSlot (s n k : Nat) :=
  let e := Nat.log 2 n
  reverseLoop e (((2*reverseLoop e s 0 + 1)*k % (2*n))/2) 0

private theorem extend (n : Nat) (f : Nat → Bool) :
    ofBits (n+1) f = if f n then ofBits n f + 2^n else ofBits n f := by
  simp [ofBits, List.range_succ]

private theorem bounded (n : Nat) (f : Nat → Bool) : ofBits n f < 2^n := by
  induction n with
  | zero => simp [ofBits]
  | succ n ih => rw [extend, pow_succ]; split <;> omega

private theorem agree (n : Nat) (f g : Nat → Bool) (h : ∀ i < n, f i = g i) :
    ofBits n f = ofBits n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [extend, extend, h n (by omega), ih (fun i hi => h i (by omega))]

private theorem acc (e x r : Nat) :
    reverseLoop e x r = reverseLoop e x 0 + 2^e*r := by
  induction e generalizing x r with
  | zero => simp [reverseLoop]
  | succ e ih =>
    rw [reverseLoop, reverseLoop, ih, ih (x/2) (2*0+x%2), pow_succ]
    ring

private theorem reverse_eq (e k x : Nat) :
    ofBits (k+e) (fun i => x.testBit (k+e-1-i)) / 2^k = reverseLoop e x 0 := by
  induction e generalizing x with
  | zero => exact Nat.div_eq_of_lt (bounded k _)
  | succ e ih =>
    rw [Nat.add_succ, extend]
    have he : ofBits (k+e) (fun i => x.testBit (k+e+1-1-i)) =
        ofBits (k+e) (fun i => (x/2).testBit (k+e-1-i)) := by
      apply agree
      intro i hi
      rw [← Nat.testBit_succ]
      congr 1
      omega
    rw [he, reverseLoop, acc e (x/2) (2*0+x%2)]
    simp [Nat.testBit_zero]
    split
    · rename_i h
      rw [pow_add, Nat.add_mul_div_left _ _ (by positivity), ih, h]
      simp
    · rename_i h
      rw [ih, show x%2 = 0 by omega]
      simp

private theorem bitrev_eq (x e : Nat) (he : e ≤ 31) : bitrev x e = reverseLoop e x 0 := by
  have hs : AluOp.apply (.sub 32) [64,e] = 64-e := by
    simp only [AluOp.apply, ofInt]
    omega
  unfold bitrev
  rw [hs]
  change ((ofBits 64 (fun i => x.testBit (64-1-i)))%B) >>> Nat.min ((64-e)%2^32) 64 = _
  rw [Nat.mod_eq_of_lt (bounded 64 _), Nat.mod_eq_of_lt (show 64-e < 2^32 by omega),
      show Nat.min (64-e) 64 = 64-e from min_eq_left (by omega), Nat.shiftRight_eq_div_pow]
  have h := reverse_eq e (64-e) x
  rw [Nat.sub_add_cancel (by omega : e ≤ 64)] at h
  exact h

private theorem reverse_mod (e i r : Nat) :
    reverseLoop e (i%2^e) r = reverseLoop e i r := by
  induction e generalizing i r with
  | zero => rfl
  | succ e ih =>
    rw [reverseLoop, reverseLoop, pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mul_right_mod, ih]

private theorem low_bit (j : Nat) : (j*2 ||| 1) = 2*j+1 := by
  have h : (j*2 ||| 1)/2 = j := by rw [Nat.or_div_two]; simp
  have t : (j*2 ||| 1)%2 = 1 := by simp
  omega

theorem slot_eq (s k e : Nat) (he : e ≤ 31) (hk : k < 2*2^e) :
    slot s k e = sourceSlot s (2^e) k := by
  have hj : reverseLoop e s 0 < 2^e := by
    rw [← reverse_eq e 0 s]
    simpa using bounded e (fun i => s.testBit (e-1-i))
  have hn : 2^e ≤ 2^31 := Nat.pow_le_pow_right (by decide) he
  let j := reverseLoop e s 0
  have h1 : (2*j+1)*k < 2^32 * 2^32 :=
    Nat.mul_lt_mul_of_lt_of_lt (by unfold j; omega) (by omega)
  rw [slot, bitrev_eq s e he, bitrev_eq _ e he]
  dsimp only [sourceSlot]
  rw [Nat.log_pow (by decide : 1 < 2), Nat.mod_mul_right_div_self, reverse_mod]
  change reverseLoop e (shr (lo (((j <<< 1)%B ||| 1)%B) k) 1) 0 = _
  rw [Nat.shiftLeft_eq, pow_one, Nat.mod_eq_of_lt (show j*2 < B by unfold j B; omega),
    low_bit, Nat.mod_eq_of_lt (show 2*j+1 < B by unfold j B; omega)]
  change reverseLoop e ((((2*j+1)*k % B)%B) >>> 1) 0 = _
  rw [Nat.mod_mod, Nat.mod_eq_of_lt (show (2*j+1)*k < B from h1), Nat.shiftRight_eq_div_pow]

theorem aut (p a s k e v : Nat) (he : e ≤ 31) (hk : k < 2*2^e) (hv : v < B) :
    Refines autBody (autParams p a s k e ++
      [.read (.sp .global) 8 (atSlot a (sourceSlot s (2^e) k)) v, .write (atSlot p s) v]) := by
  have h := aut_trace p a s k e v
  rw [slot_eq s k e he hk, Nat.mod_eq_of_lt hv] at h
  exact h

#print axioms slot_eq
#print axioms aut
end ExpLUT
