import PE.ExpLUT.Practical.PackedRing.Basis

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
def rev (d i : ℕ) := reverseLoop d i 0

theorem loop_acc (d i r : ℕ) : reverseLoop d i r = 2^d*r+rev d i := by
  induction d generalizing i r with
  | zero => simp [rev,reverseLoop]
  | succ d ih =>
    change reverseLoop d (i/2) (2*r+i%2) = _ + reverseLoop d (i/2) (2*0+i%2)
    rw [ih,ih (i/2) (2*0+i%2),pow_succ]
    ring

theorem rev_succ (d i : ℕ) : rev (d+1) i = 2^d*(i%2)+rev d (i/2) := by
  change reverseLoop d (i/2) (2*0+i%2) = _
  rw [loop_acc];simp

theorem rev_append (d k a : ℕ) (hb : b < 2^k) :
    rev (d+k) (2^k*a+b) = 2^d*rev k b + rev d a := by
  induction k generalizing b with
  | zero =>
    have : b = 0 := by simpa using hb
    simp [rev,this,reverseLoop]
  | succ k ih =>
    rw [pow_succ] at hb
    rw [← Nat.add_assoc,rev_succ,pow_succ',mul_assoc,Nat.mul_add_mod,
      Nat.mul_add_div (by decide),ih (by omega),rev_succ k,pow_add]
    ring

theorem rev_zero (d : ℕ) : rev d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [rev_succ,ih]

theorem rev_pad (d k : ℕ) (hi : i < 2^d) : rev (d+k) i = 2^k * rev d i := by
  simpa [rev_zero,add_comm] using rev_append k d 0 hi

theorem rev_bound (d i : ℕ) : rev d i < 2^d := by
  induction d generalizing i with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    rw [rev_succ,pow_succ]
    have := ih (i/2)
    rcases Nat.mod_two_eq_zero_or_one i with h|h <;> rw [h] <;> simp <;> omega

theorem rev_half (d : ℕ) (hi : i < 2^d) :
    rev (d+1) i = 2*rev d i ∧ rev (d+1) (2^d+i) = 2*rev d i+1 := by
  have h := rev_append 1 d 1 hi
  rw [show 1+d=d+1 by omega,show rev 1 1=1 by rfl,mul_one] at h
  exact ⟨rev_pad d 1 hi,h⟩

theorem rev_mod (d i : ℕ) : rev d (i%2^d) = rev d i := by
  have h := rev_append 0 d (i/2^d) (Nat.mod_lt i (by positivity : 0 < 2^d))
  rw [add_comm _ (i%_),Nat.mod_add_div,zero_add,pow_zero,one_mul] at h
  exact (h.trans (Nat.add_zero _)).symm

def exponent (d g : ℕ) := rev 15 (2^d+g)

theorem exponent_eq {g : ℕ} (hl : d+(k+1)=15) (hg : g < 2^d) :
    exponent d g = (2*rev d g+1)*2^k := by
  unfold exponent
  rw [show 15=d+1+k by omega,rev_pad (d+1) k (by rw [pow_succ];omega),
    (rev_half _ hg).2,mul_comm]

theorem exp_range {g : ℕ} (hl : d+(k+1)=15) (hg : g < 2^d) :
    0 < exponent d g ∧ exponent d g < N :=
  ⟨by rw [exponent_eq hl hg]; positivity,rev_bound _ _⟩

theorem reverse_slot (s : ℕ) : reverseBits s N = rev 15 s := by
  rw [reverseBits,show Nat.log 2 N = 15 by decide +kernel];rfl

theorem brev32 (s : ℕ) :
    rev 32 s >>> 17 = rev 15 (s%32768) := by
  rw [Nat.shiftRight_eq_div_pow,← rev_mod 32 s]
  have he := rev_append 17 15 (s/2^15) (Nat.mod_lt s (by decide : 0 < 2^15))
  have hx := rev_bound 17 (s/2^15)
  rw [add_comm _ (s%_),Nat.mod_add_div] at he
  rw [rev_mod,show 32=17+15 by rfl,he,Nat.mul_add_div (by decide),Nat.div_eq_of_lt hx,add_zero]
  rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
