import PE.ExpLUT.Practical.CircuitUniformSchurStep

/-! Allow an exceptional step to double the working precision.
All other steps have additive growth. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Precision
open FixedPoint ExpLUTSaved.KeyNet
open ExpLUTSaved.Net ExpLUTSaved.RingNet ExpLUTSaved.EncNet
open SpectralSampler PreimageSampling FinitePE BlockSampler
open scoped ComplexConjugate
variable {n m k h b s : ℕ} {p : Params} {P : Profile p} {f : BlockSampler.Factors}

variable {S : Type} {G : Ctx S} {A : S → LDL.Mat n}

inductive Within (h : ℕ) : {d : ℕ} → LDL.Mat d → ℕ → Prop
| nil (M : LDL.Mat 0) (r : ℕ) : Within h M r
| regular {d r : ℕ} {M : LDL.Mat (d+1)}
    (le : ∀ i : Fin d, height (LDL.column 64 M i.succ) ≤ h)
    (more : Within h (LDL.trailing 64 M) r) : Within h M r
| exceptional {d r : ℕ} {M : LDL.Mat (d+1)}
    (more : Within h (LDL.trailing 64 M) r) : Within h M (r+1)

theorem all (M : LDL.Mat n) : Within h M n := by
  induction n with
  | zero => exact .nil _ _
  | succ _ ih => exact .exceptional (ih _)

theorem regular {M : LDL.Mat n} (e : StableColumns h M) : Within h M 0 := by
  induction n with
  | zero => exact .nil _ _
  | succ _ ih => exact .regular (head e) (ih (next e))

def allowance (n k h b : ℕ) := 2^b*(k+66+n*(h+2))

theorem allowance_le : k+66 ≤ allowance n k h b :=
  (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

theorem ordinary :
    allowance n (k+h+2) h b ≤ allowance (n+1) k h b := by
  unfold allowance
  rw [Nat.succ_mul]
  exact Nat.mul_le_mul_left _ (by omega)

theorem enlarge :
    allowance n (k+divWidth k+2) h b ≤ allowance (n+1) k h (b+1) := by
  unfold allowance divWidth
  rw [Nat.succ_mul,pow_succ,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem growth {G : Ctx Unit} {A : LDL.Mat n} (w : Matrix n k G (fun _ => A)) (hk : 1 ≤ k)
    (e : Within h A b) : peak A+66 ≤ allowance n k h b := by
  induction n generalizing b k G with
  | zero =>
    rw [peak]
    exact (Nat.add_le_add_right (Nat.zero_le k) 66).trans allowance_le
  | succ n ih =>
    obtain ⟨D,p,l⟩ := vector sc (x := fun _ : Unit => LDL.column 64 A) (columnNet hk w)
    have a : Matrix (n+1) k D (fun _ => A) := sv _ (sv _ sc) p.sub w
    have mx : (Finset.univ.sup fun i => Finset.univ.sup fun j => height (A i j)) ≤ k :=
      Finset.sup_le fun i _ => Finset.sup_le fun j _ => complexWidth (a i j) ()
    rw [peak,←max_add_add_right]
    refine max_le ((Nat.add_le_add_right mx 66).trans allowance_le) ?_
    have step (r u : ℕ) (L : ∀ i : Fin n, height (LDL.column 64 A i.succ) ≤ u)
        (W : Within h (LDL.trailing 64 A) r) :
        peak (LDL.trailing 64 A)+66 ≤ allowance n (k+u+2) h r := by
      obtain ⟨_,_,z⟩ := vector (sv _ sc) (x := fun _ : Unit => LDL.trailing 64 A)
        (fun i => Calc.vec sc (fun j => trail a l (fun _ => L) i j))
      exact ih z (by omega) W
    cases e with
    | regular le more =>
      exact (step b h le more).trans ordinary
    | exceptional more =>
      exact (step _ (divWidth k) (fun i => complexWidth (l i.succ) ()) more).trans enlarge

end Precision
end ExpLUTSaved.Uniform
