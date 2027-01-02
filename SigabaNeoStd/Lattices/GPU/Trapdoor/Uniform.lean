import SigabaNeoStd.Lattices.Algo.Rejection
import SigabaNeoStd.Lattices.GPU.Trapdoor.Bounds

/-! # Uniform coefficients in the trapdoor key tape

The key generator uses disjoint runs of 64-bit words. Each coefficient uses
the library's finite rejection sampler. A failed public coefficient is zero.
For a failed secret coefficient the fallback is the midpoint before centering.
Both kinds of exhaustion are reported even if another coefficient succeeds.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

abbrev WordTape := ℕ → Fin (2^64)

namespace Uniform

def sample (coins : WordTape) (p start trials : ℕ) : Option ℕ :=
  if h : p = 0 then none else
    letI : NeZero p := ⟨h⟩
    (Algo.Rejection.first (2^64) p trials (fun i => coins (start+i.val))).map Fin.val

def cutoff (p : ℕ) := 2^64 / p * p

def flag (r : Option ℕ) : ℕ := r.isNone.toNat

variable {s : Shape} {p start trials : ℕ} {coins : WordTape}

theorem sample_zero (p start : ℕ) : sample coins p start 0 = none := by
  simp [sample,Algo.Rejection.first]

theorem sample_succ (hp : 0 < p) :
    sample coins p start (trials+1) =
      if (coins start).val < cutoff p then some ((coins start).val%p)
      else sample coins p (start+1) trials := by
  simp only [sample,dite_eq_right hp.ne']
  rw [Algo.Rejection.first]
  have eq : (fun i : Fin trials => coins (start+i.succ.val)) =
      (fun i : Fin trials => coins (start+1+i.val)) := by
    funext i
    simp only [Fin.val_succ]
    congr 1
    omega
  simp only [Fin.val_zero,Nat.add_zero,eq,cutoff]
  rw [apply_ite (Option.map Fin.val)]
  rfl

theorem sample_one (pos : 0 < trials) :
    sample coins 1 start trials = some 0 := by
  cases trials with
  | zero => contradiction
  | succ n =>
    rw [sample_succ (by decide : 0 < 1)]
    rw [ite_eq_left (show (coins start).val < cutoff 1 by simp [cutoff]), Nat.mod_one]

theorem value_lt (hp : 0 < p) {fallback : ℕ} (hf : fallback < p) :
    (sample coins p start trials).getD fallback < p := by
  have : NeZero p := ⟨hp.ne'⟩
  simp only [sample,dite_eq_right hp.ne']
  cases Algo.Rejection.first (2^64) p trials (fun i => coins (start+i.val)) with
  | none => exact hf
  | some r => exact r.isLt

theorem flag_le (r : Option ℕ) : flag r ≤ 1 := by cases r <;> simp [flag]

theorem cutoff_le (p : ℕ) : cutoff p ≤ 2^64 := Nat.div_mul_le_self _ _

/-- The device can compute the exact cutoff with a single word for each
odd interval of size greater than one. Size one is handled separately. -/
theorem cutoff_eq (hp : 1 < p) (odd : Odd p) :
    cutoff p = (2^64-1) - (2^64-1)%p := by
  have hn : ¬ p ∣ 2^64 := fun d => hp.ne
    (((Nat.coprime_two_left.mpr odd).pow_left 64).symm.eq_one_of_dvd d).symm
  have pos : 0 < 2^64%p := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hn)
  have h := Nat.div_add_mod (2^64) p
  have lim := Nat.mod_lt (2^64) (show 0 < p by omega)
  have eq : (2^64-1)/p = 2^64/p := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.succ_mul,Nat.mul_comm]; omega
  rw [Nat.mod_eq_sub_div_mul,eq]
  rw [cutoff,Nat.mul_comm (2^64/p)]
  omega

theorem cutoff_lt (hp : 1 < p) (odd : Odd p) : cutoff p < 2^64 := by
  rw [cutoff_eq hp odd]
  omega

def pubIndex (s : Shape) (tower i : ℕ) :=
  (i/s.n*s.count+tower)*s.n+i%s.n

def publicDraw (s : Shape) (coins : WordTape) (m : Modulus) (tower i : ℕ) :=
  sample coins m.p (pubIndex s tower i*s.sampling.publicTrials) s.sampling.publicTrials

def width (s : Shape) := 2*s.sampling.radius+1

def secretStart (s : Shape) (i : ℕ) :=
  s.n*s.m*s.sampling.publicTrials*s.count+i*s.sampling.secretTrials

def secret (s : Shape) (coins : WordTape) (i : ℕ) :=
  sample coins (width s) (secretStart s i) s.sampling.secretTrials

def centered (s : Shape) (coins : WordTape) (i : ℕ) : ℤ :=
  ((secret s coins i).getD s.sampling.radius:ℤ)-s.sampling.radius

theorem centered_range (s : Shape) (coins : WordTape) (i : ℕ) :
    -(s.sampling.radius:ℤ) ≤ centered s coins i ∧ centered s coins i ≤ s.sampling.radius := by
  have hs : s.sampling.radius < width s := by unfold width; omega
  have lt : (secret s coins i).getD s.sampling.radius < width s :=
    value_lt (by omega) hs
  unfold width at lt
  unfold centered
  omega

theorem singleton (h : s.Valid) (zero : s.sampling.radius = 0) (coins : WordTape) (i : ℕ) :
    secret s coins i = some 0 := by
  rw [secret,width,zero,Nat.mul_zero,Nat.zero_add]
  exact sample_one h.sampling.secretTrials

end Uniform
end SigabaNeo.Lattices.GPU.Trapdoor
