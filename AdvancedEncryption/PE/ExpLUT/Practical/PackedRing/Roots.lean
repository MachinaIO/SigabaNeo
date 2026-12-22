import PE.ExpLUT.Practical.PackedRing.Basis

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
def binary (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,v => v
  | k+1,x,e,v =>
    if e = 0 then v else
    binary m k (x*x%m) (e/2) (if e%2 = 1 then v*x%m else v)

def power (m x e : ℕ) := binary m 24 x e 1

theorem binary_rep (h : Valid m) {x e v : ℕ}
    (he : e < 2^k) (hv : v < m) :
    Rep m (binary m k x e v) ((v : ZMod m) * x^e) := by
  induction k generalizing x e v with
  | zero =>
    have : e = 0 := by simpa using he
    simp only [this,binary,pow_zero,mul_one]
    exact ⟨hv,rfl⟩
  | succ k ih =>
    rw [pow_succ] at he
    rw [binary]
    split
    · rename_i hz;rw [hz,pow_zero,mul_one];exact ⟨hv,rfl⟩
    have ha {v : ℕ} := ih (v := v) (x := x*x%m) (e := e/2) (by omega)
    split
    · have hh := ha (Nat.mod_lt (v*x) (pos h))
      conv_rhs => rhs; rhs; rw [show e=2*(e/2)+1 by omega]
      rw [pow_succ,pow_mul]
      simpa only [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,← sq,mul_assoc,mul_left_comm,mul_comm] using hh
    · have hh := ha hv
      conv_rhs => rhs; rhs; rw [show e=2*(e/2) by omega]
      rw [pow_mul]
      simpa only [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,← sq] using hh

theorem power_rep (h : Valid m) (x : ℕ) (he : a < 2^24) :
    Rep m (power m x a) ((x:ZMod m)^a) := by
  simpa only [Nat.cast_one,one_mul,power] using binary_rep (x := x) h he (prime h).one_lt

def search (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,w => w
  | k+1,a,w => if power m w N = m-1 then w else
      search m k (a+1) (power m a ((m-1)/65536))

def psi (m : ℕ) := search m 10 2 1

set_option maxHeartbeats 5000000 in
theorem searched : ∀ m ∈ basis, psi m < m ∧ power m (psi m) N = m-1 := by
  decide +kernel

theorem primitive (h : Valid m) : (psi m : ZMod m)^N = -1 := by
  rw [← (power_rep h (psi m) (a := N) (by decide)).eq,(searched m h).2,
    Nat.cast_sub (prime h).one_lt.le,ZMod.natCast_self,Nat.cast_one,zero_sub]

theorem period (h : Valid m) : (psi m : ZMod m)^65536 = 1 := by
  rw [show 65536=N*2 by rfl,pow_mul,primitive h];ring

def inverse (m x : ℕ) := power m x (m-2)

theorem inverse_rep (h : Valid m) (he : a.Coprime m) :
    Rep m (inverse m a) (a:ZMod m)⁻¹ := by
  let : Fact m.Prime := ⟨prime h⟩
  have hp := limits h
  have hh := power_rep h a (a := m-2) (by omega)
  have hn : (a:ZMod m) ≠ 0 := by
    intro h₀
    have := ZMod.coe_mul_inv_eq_one a he
    rw [h₀,zero_mul] at this
    exact zero_ne_one this
  have hi : (a:ZMod m) * (a:ZMod m)^(m-2) = 1 := by
    rw [← pow_succ',show m-2+1=m-1 by omega,ZMod.pow_card_sub_one_eq_one hn]
  rw [ZMod.inv_eq_of_mul_eq_one _ _ _ hi]
  exact hh

def twiddle (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => twiddle m j * psi m % m

theorem twiddle_rep (h : Valid m) (j : ℕ) :
    Rep m (twiddle m j) ((psi m:ZMod m)^j) := by
  induction j with
  | zero => exact ⟨(prime h).one_lt,by simp [twiddle]⟩
  | succ j ih =>
    rw [twiddle,pow_succ]
    exact ⟨Nat.mod_lt _ (pos h),by rw [ZMod.natCast_mod,Nat.cast_mul,ih.eq]⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
