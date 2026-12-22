import SigabaNeoStd.Lattices.Automorphism.Norm

/-! The bit-reversed odd-root layout in gpu/explut_pe/slots.cuh.
All indices and products use natural numbers, so the machine implementation
requires the intermediates to fit in size_t. -/
namespace AdvancedEncryption.ExpLUT.Practical
open SigabaNeo.Lattices

/-- Each pass shifts one low bit from i into the accumulator. -/
def reverseLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r
  | e+1, i, r => reverseLoop e (i/2) (2*r + i%2)

/-- Shifting n until it reaches one takes floor(log₂ n) passes. -/
def reverseBits (i n : ℕ) := reverseLoop (Nat.log 2 n) i 0

def sourceSlot (s n k : ℕ) :=
  reverseBits (((2*reverseBits s n + 1)*k % (2*n))/2) n

private theorem pass (e i r : ℕ) :
    reverseLoop (e+1) i r = reverseLoop e (i/2) (2*r+i%2) := rfl

private theorem loop_last (e i r : ℕ) :
    reverseLoop (e+1) i r = 2 * reverseLoop e i r + i / 2^e % 2 := by
  induction e generalizing i r with
  | zero => simp [reverseLoop]
  | succ e ih =>
    rw [reverseLoop, ih, pass e i, Nat.div_div_eq_div_mul, pow_succ']

private theorem loop_lt (e i : ℕ) : reverseLoop e i 0 < 2^e := by
  induction e with
  | zero => simp [reverseLoop]
  | succ e ih => rw [loop_last, pow_succ]; omega

private theorem loop_acc (e i r : ℕ) :
    reverseLoop e i r = reverseLoop e i 0 + 2^e*r := by
  induction e with
  | zero => simp [reverseLoop]
  | succ e ih => rw [loop_last, loop_last e i 0, ih, pow_succ]; ring

private theorem loop_inv (e i : ℕ) (hi : i < 2^e) :
    reverseLoop e (reverseLoop e i 0) 0 = i := by
  induction e generalizing i with
  | zero => simp [reverseLoop] at *; omega
  | succ e ih =>
    rw [loop_last, pass e i, mul_zero, zero_add, loop_acc e (i/2)]
    have h := loop_lt e (i/2)
    have ht : i/2 < 2^e := by rw [pow_succ] at hi; omega
    have hd : (reverseLoop e (i/2) 0 + 2^e*(i%2)) / 2^e = i%2 := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]
    have hm : reverseLoop e (reverseLoop e (i/2) 0 + 2^e*(i%2)) 0 =
        reverseLoop e (reverseLoop e (i/2) 0) 0 := by
      suffices ∀ d x y r : ℕ, reverseLoop d (x + 2^d*y) r = reverseLoop d x r by
        apply this
      intro d x y r
      induction d generalizing x r with
      | zero => rfl
      | succ d hd =>
        rw [reverseLoop, pass d x, pow_succ', mul_assoc,
          Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left, hd]
    rw [hd, hm, ih _ ht]
    omega

variable {n e k : ℕ}

theorem reverseBits_lt (hn : n = 2^e) (i : ℕ) : reverseBits i n < n := by
  subst n
  simpa only [reverseBits, Nat.log_pow (by decide : 1 < 2)] using loop_lt e i

theorem reverseBits_inv (hn : n = 2^e) (i : ℕ) (hi : i < n) :
    reverseBits (reverseBits i n) n = i := by
  subst n
  simpa only [reverseBits, Nat.log_pow (by decide : 1 < 2)] using loop_inv e i hi

theorem reverseBits_involutive (hn : n = 2^e) :
    Function.Involutive (fun i : Fin n ↦ (⟨reverseBits i n, reverseBits_lt hn i⟩ : Fin n)) :=
  fun i ↦ Fin.ext (reverseBits_inv hn _ i.isLt)

def slotMap (hn : n = 2^e) (k : ℕ) (s : Fin n) : Fin n :=
  ⟨sourceSlot s n k, reverseBits_lt hn _⟩

def slotExponent (s n : ℕ) := 2*reverseBits s n + 1

theorem sourceSlot_exponent (hn : n = 2^e) (hk : Odd k) (s : ℕ) :
    slotExponent (sourceSlot s n k) n = slotExponent s n * k % (2*n) := by
  have hn' : 0 < n := hn.symm ▸ (by positivity : 0 < 2^e)
  have h := Nat.mod_lt (slotExponent s n * k) (show 0 < 2*n by positivity)
  have hodd : Odd (slotExponent s n * k) := Odd.mul ⟨_,rfl⟩ hk
  have hmod := Nat.odd_iff.mp hodd
  rw [← Nat.mod_mod_of_dvd _ (show 2 ∣ 2*n from dvd_mul_right _ _)] at hmod
  change 2*reverseBits (reverseBits ((slotExponent s n*k % (2*n))/2) n) n + 1 = _
  rw [reverseBits_inv hn _ (by omega)]
  omega

private theorem slot_cancel (hn : n = 2^e) {l : ℕ} (hk : Odd k) (hl : Odd l)
    (h : k*l ≡ 1 [MOD 2*n]) (s : Fin n) :
    slotMap hn l (slotMap hn k s) = s := by
  have he : slotExponent (slotMap hn l (slotMap hn k s)) n = slotExponent s n := by
    change slotExponent (sourceSlot (sourceSlot s n k) n l) n = _
    rw [sourceSlot_exponent hn hl, sourceSlot_exponent hn hk, Nat.mod_mul_mod, mul_assoc]
    have hm := h.mul_left (slotExponent s n)
    rw [mul_one] at hm
    exact Eq.trans hm (Nat.mod_eq_of_lt (by unfold slotExponent; have := reverseBits_lt hn s; omega))
  unfold slotExponent at he
  apply Fin.ext
  rw [← reverseBits_inv hn _ (slotMap hn l (slotMap hn k s)).isLt,
    ← reverseBits_inv hn _ s.isLt]
  congr 1
  omega

/-- The inverse permutation uses the inverse odd multiplier modulo 2n. -/
def slotPerm (hn : n = 2^e) (hk : Odd k) : Equiv.Perm (Fin n) := by
  let l := ((k : ZMod (2*n))⁻¹).val
  have hc : k.Coprime (2*n) := by
    rw [hn, ← pow_succ']
    exact coprime_pow_two hk _
  have h : k*l ≡ 1 [MOD 2*n] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, Nat.cast_one]
    exact ZMod.mul_val_inv hc
  have hl : Odd l := by
    have h2 := h.of_dvd (show 2 ∣ 2*n from dvd_mul_right _ _)
    change k*l % 2 = 1 % 2 at h2
    rw [Nat.mul_mod, Nat.odd_iff.mp hk, one_mul, Nat.mod_mod] at h2
    exact Nat.odd_iff.mpr h2
  exact ⟨slotMap hn k, slotMap hn l, slot_cancel hn hk hl h,
    slot_cancel hn hl hk (by rw [mul_comm l k]; exact h)⟩

theorem slotPerm_symm_apply (hn : n = 2^e) (hk : Odd k) (s : Fin n) :
    ((slotPerm hn hk).symm s).val = sourceSlot s n ((k : ZMod (2*n))⁻¹).val := rfl

theorem sourceSlot_bijective (hn : n = 2^e) (hk : Odd k) :
    Function.Bijective (slotMap hn k) := (slotPerm hn hk).bijective

variable {R : Type*} [CommRing R]

def nttAt (ψ : R) (a : Fin n → R) (s : ℕ) :=
  ∑ j : Fin n, a j * (ψ ^ slotExponent s n) ^ j.val

/-- The identity only needs the negacyclic root equation, so it applies
in particular to primitive 2n-th roots satisfying that equation. -/
theorem ntt_automorphism (hn : n = 2^e) (hk : Odd k) (ψ : R) (hψ : ψ^n = -1)
    (a : Fin n → R) (s : Fin n) :
    nttAt ψ (autCoeffs n k a) s = nttAt ψ a (sourceSlot s n k) := by
  have hc : k.Coprime n := hn.symm ▸ coprime_pow_two hk e
  have hp : ψ^(2*n) = 1 := by rw [mul_comm, pow_mul, hψ]; simp
  let z := ψ ^ slotExponent s n
  have hz : z^n = -1 := by
    unfold z
    rw [← pow_mul, mul_comm, pow_mul, hψ]
    exact (show Odd (slotExponent s n) from ⟨_,rfl⟩).neg_one_pow
  unfold nttAt
  rw [sourceSlot_exponent hn hk, ← pow_eq_pow_mod _ hp, pow_mul,
    ← Equiv.sum_comp (autPerm hc)]
  apply Finset.sum_congr rfl
  intro j _
  rw [autPerm_apply, autCoeffs_autPos hc]
  change autSign n k j * a j * z ^ (k*j.val % n) = a j * (z^k)^j.val
  rw [← pow_mul z k]
  have hh : z ^ (k*j.val) = z ^ (k*j.val % n) * autSign n k j := by
    conv_lhs => rw [← Nat.mod_add_div (k*j.val) n, pow_add, pow_mul, hz,
      neg_one_pow_eq_pow_mod_two]
    unfold autSign
    have h := Nat.mod_lt (k*j.val/n) (by decide : 0 < 2)
    rcases (by omega : k*j.val/n%2 = 0 ∨ k*j.val/n%2 = 1) with h0|h1
    · simp [h0]
    · simp [h1]
  rw [hh]
  ring

end AdvancedEncryption.ExpLUT.Practical
