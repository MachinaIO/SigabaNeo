import SigabaNeoStd.Circuit.RingOps.Encoding
import SigabaNeoStd.Lattices.Algo.NegaG
import SigabaNeoStd.Lattices.GPU.Runtime.Contraction

/-! Coefficient arithmetic on the original ring ports. The modulus is
applied after contraction, so no factorization of 2^K-1 is required. -/

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX SigabaNeo.Fixed PtxSym
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

open Cslib SigabaNeo.Circuit.RingOps SigabaNeo.Lattices.Algo NegaG
namespace Ring

variable {N K n : ℕ} {l : List Artifact} (h : HasImages l)

theorem val_lt (hK : 0 < K) (a : ZMod (modQ K)) : a.val < 2^K := by
  let := neZero_modQ hK
  exact (ZMod.val_lt a).trans_le (Nat.sub_le _ _)

def encode (N K n : ℕ) (out : ℕ → ℕ → ℕ) : List ℕ :=
  rlist N K n (fun r => Negacyclic.ofCoeffs fun i => (out r i : ZMod (modQ K)))

theorem encode_eq (out : ℕ → ℕ → ℕ) (x : ℕ → RR N K)
    (eq : 0 < K → ∀ r < n, ∀ i : Fin N, (out r i : ZMod (modQ K)) = (x r).coeffs i) :
    encode N K n out = rlist N K n x := by
  cases K with
  | zero => simp [encode,rlist,rcoefs,Nat.mod_one]
  | succ k =>
    apply rlist_congr
    intro r hr
    apply Negacyclic.ext
    exact funext (eq (Nat.succ_pos _) r hr)

def flat (x : ℕ → RR N K) (k : ℕ) := (coefG (x (k/N)) (k%N)).val

theorem flat_at (x : ℕ → RR N K) (r : ℕ) (i : Fin N) :
    flat x (r*N+i.val) = ((x r).coeffs i).val := by
  rw [flat,Digits.row _ i.isLt,Digits.column _ i.isLt,coefG_val]

def add (n : ℕ) (x y : ℕ → RR N K) : Checked l (List ℕ) :=
  (Digits.add h (n*N) K (flat x) (flat y)).map fun z =>
    encode N K n (fun r i => z (r*N+i))

theorem value_add (n : ℕ) (x y : ℕ → RR N K) :
    (add h n x y).value = rlist N K n (fun r => x r + y r) := by
  rw [add,Checked.value_map]
  apply encode_eq
  intro hK r hr i
  let := neZero_modQ hK
  simp only [Digits.value_add h K (flat x) (flat y) (Digits.within hr i.isLt)
    (val_lt hK _) (val_lt hK _),flat_at,Nat.cast_add,ZMod.natCast_zmod_val,Negacyclic.coeffs_add,
    Pi.add_apply]

/-- Each pair in a dot product occupies 2N coefficient slots. The first
operand is reversed. The second stores a negated prefix for the wrapped
terms of the negacyclic convolution. -/
def reversed (y : ℕ → RR N K) :=
  Digits.flatten (N+N) fun r j => if j < N then (coefG (y r) (N-1-j)).val else 0

def extended (x : ℕ → RR N K) :=
  Digits.flatten (N+N) fun r k =>
    (if k < N-1 then -coefG (x r) (k+1) else coefG (x r) (k-(N-1))).val

theorem reversed_bound (hK : 0 < K) (y : ℕ → RR N K) (j : ℕ) :
    reversed y j < 2^K := by
  simp only [reversed,Digits.flatten]
  split
  · exact val_lt hK _
  · exact Nat.two_pow_pos _

theorem extended_bound (hK : 0 < K) (x : ℕ → RR N K) (j : ℕ) :
    extended x j < 2^K := val_lt hK _

theorem term (hK : 0 < K) (x y : ℕ → RR N K) (r : ℕ) (i : Fin N)
    {j : ℕ} (hj : j < N) :
    ((reversed y (r*(N+N)+j) * extended x (i.val+(r*(N+N)+j)) : ℕ) : ZMod (modQ K)) =
      negaTerm N (coefG (x r)) (coefG (y r)) i.val (N-1-j) := by
  let := neZero_modQ hK
  have hi := i.isLt
  rw [reversed,Digits.flatten_at _ _ (by omega),ite_eq_left hj,
    show i.val+(r*(N+N)+j) = r*(N+N)+(i.val+j) by omega,
    extended,Digits.flatten_at _ _ (by omega),Nat.cast_mul,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,negaTerm]
  by_cases h₁ : N-1-j ≤ i.val
  · rw [ite_eq_left h₁,ite_eq_right (by omega),show i.val+j-(N-1) = i.val-(N-1-j) by omega,
      mul_comm]
  · rw [ite_eq_right h₁,ite_eq_left (by omega),show i.val+j+1 = N+i.val-(N-1-j) by omega,
      mul_neg,mul_comm]

theorem pair (hK : 0 < K) (x y : ℕ → RR N K) (r : ℕ) (i : Fin N) :
    (∑ j ∈ Finset.range (N+N),
      ((reversed y (r*(N+N)+j) * extended x (i.val+(r*(N+N)+j)) : ℕ) : ZMod (modQ K))) =
      (x r * y r).coeffs i := by
  rw [Finset.sum_range_add]
  have padding (j : ℕ) (hj : j ∈ Finset.range N) : reversed y (r*(N+N)+(N+j)) = 0 := by
    have := Finset.mem_range.mp hj
    rw [reversed,Digits.flatten_at _ _ (by omega),ite_eq_right (by omega)]
  rw [Finset.sum_eq_zero (s := Finset.range N)
    (f := fun j => ((reversed y (r*(N+N)+(N+j)) * extended x
      (i.val+(r*(N+N)+(N+j))) : ℕ) : ZMod (modQ K))) (fun j hj => by
        rw [padding j hj,Nat.zero_mul,Nat.cast_zero]),add_zero]
  rw [show (x r * y r).coeffs i = _ from coeffs_mul_eq_sumG _ _ _ i.isLt,
    ← Finset.sum_range_reflect (negaTerm N (coefG (x r)) (coefG (y r)) i.val) N]
  exact Finset.sum_congr rfl fun j hj => term hK x y r i (Finset.mem_range.mp hj)

/-- Batch the output polynomials on the group axis. Each group computes
all coefficients of one matrix entry, including the inner sum. -/
def entries (n t : ℕ) (x y : ℕ → ℕ → RR N K) : Checked l (ℕ → RR N K) :=
  (Contraction.windows h n N (t*(N+N)) K (reversed ∘ y) (extended ∘ x)).map fun z r =>
    Negacyclic.ofCoeffs fun i => (z r i : ZMod (modQ K))

theorem value_entries (hK : 0 < K) (n t : ℕ) (x y : ℕ → ℕ → RR N K)
    {r : ℕ} (hr : r < n) :
    (entries h n t x y).value r = ∑ j ∈ Finset.range t, x r j * y r j := by
  rw [entries,Checked.value_map]
  apply Negacyclic.ext
  funext i
  rw [Negacyclic.coeffs_ofCoeffs,Contraction.value _ _ _ _ _ hr i.isLt
    (fun j _ => reversed_bound hK (y r) j) (fun j _ => extended_bound hK (x r) _),
    Contraction.sum_rows,Nat.cast_sum,Negacyclic.coeffs_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_sum]; exact pair hK (x r) (y r) j i

def matrix (n t : ℕ) (x y : ℕ → ℕ → RR N K) : Checked l (List ℕ) :=
  (entries h n t x y).map (rlist N K n)

theorem value_matrix (n t : ℕ) (x y : ℕ → ℕ → RR N K) :
    (matrix h n t x y).value =
      rlist N K n (fun r => ∑ j ∈ Finset.range t, x r j * y r j) := by
  rw [matrix,Checked.value_map]
  cases K with
  | zero => simp [rlist,rcoefs,Nat.mod_one]
  | succ k => exact rlist_congr (fun _ hr => value_entries h (Nat.succ_pos _) _ _ _ _ hr)

end Ring
end SigabaNeo.Lattices.GPU.Runtime
