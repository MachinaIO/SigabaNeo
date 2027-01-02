import SigabaNeoStd.Lattices.GPU.Runtime.Route
import SigabaNeoStd.Circuit.RingOps.Direct.Lookup

/-! Signed substitution and lookup. Every level of the reduction tree
combines all output rows in a common array of carry-preserving additions. -/

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX SigabaNeo.Fixed PtxSym
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
open Cslib SigabaNeo.Circuit.RingOps SigabaNeo.Lattices SigabaNeo.Lattices.Algo NegaG
open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit.Direct.Kernels (rotation_eq shift_coeff)
open SigabaNeo.Circuit.Direct.Block (lutRotation)

namespace Lookup

variable {N K n : ℕ} {l : List Artifact} (h : HasImages l)

def monomial (N K p : ℕ) : Checked l (List ℕ) :=
  (Route.pick h (K := K) N (fun i => decide (p%(2*N) = i+N)) (fun _ => -1)
    (fun i => if p%(2*N) = i then 1 else 0)).map fun v =>
      rcoefs N K (Negacyclic.ofCoeffs fun i => v i)

theorem value_monomial (N K p : ℕ) :
    (monomial h N K p).value = rcoefs N K (monoX N ^ p) := by
  rw [monomial,Checked.value_map,monoX_pow,rcoefs,rcoefs]
  apply congrArg List.ofFn
  funext i
  cases K with
  | zero => simp [Nat.mod_one]
  | succ k =>
    rw [Negacyclic.coeffs_ofCoeffs,Route.value_pick _ (Nat.succ_pos k) _ _ _ i.isLt,
      mono,Negacyclic.coeffs_ofCoeffs,monoCoeffs]
    by_cases e : p%(2*N) = i.val+N
    · have := i.isLt
      simp [e,show N ≠ 0 by omega]
    · simp [e]

def wire (x : ℕ → RR N K) (j : ℕ) := coefG (x (j/N)) (j%N)

/-- Public destinations; more than one contribution may arrive when the
exponent and degree are not relatively prime. -/
def substitute (n g : ℕ) (x : ℕ → RR N K) : Checked l (List ℕ) :=
  let dest := fun j => g*j%(2*N)
  (Route.pick h (n*N) (fun j => decide (dest (j%N) ≥ N)) (fun j => -wire x j) (wire x)).map
    fun z => rlist N K n fun r => Negacyclic.ofCoeffs fun i =>
      ∑ j : Fin N, if dest j = i.val ∨ dest j = i.val+N then z (r*N+j) else 0

theorem value_substitute (n g : ℕ) (x : ℕ → RR N K) :
    (substitute h n g x).value = rlist N K n (fun r => aut N g (x r)) := by
  simp only [substitute,Checked.value_map]
  apply Route.same
  intro hK r hr
  apply Negacyclic.ext
  funext i
  rw [Negacyclic.coeffs_ofCoeffs,aut,Negacyclic.coeffs_ofCoeffs,autCoeffs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Route.value_pick _ hK _ _ _ (Digits.within hr j.isLt),wire,Digits.row _ j.isLt,
    Digits.column _ j.isLt,coefG_val]
  have := i.isLt
  simp only [decide_eq_true_eq]
  split_ifs <;> first | omega | simp

def side (b : ℕ) (f : ℕ → ℕ → ZMod (modQ K)) (s i : ℕ) :=
  (f (i/2^b) (s+i%2^b)).val

def reduce (n : ℕ) : ℕ → (ℕ → ℕ → ZMod (modQ K)) → Checked l (ℕ → ZMod (modQ K))
  | 0, f => .pure fun i => f i 0
  | b+1, f =>
    (Digits.add h (n*2^b) K (side b f 0) (side b f (2^b))).bind fun z =>
      reduce n b fun i j => (z (i*2^b+j) : ZMod (modQ K))

theorem value_reduce (hK : 0 < K) (b : ℕ) (f : ℕ → ℕ → ZMod (modQ K))
    {i : ℕ} (hi : i < n) :
    (reduce h n b f).value i = ∑ j ∈ Finset.range (2^b), f i j := by
  let := neZero_modQ hK
  induction b generalizing f with
  | zero => simp [reduce]
  | succ b ih =>
    rw [reduce,Checked.value_bind,ih,pow_succ,Nat.mul_two,Finset.sum_range_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [Digits.value_add h K (side b f 0) (side b f (2^b)) (Digits.within hi hj')
      (Ring.val_lt hK _) (Ring.val_lt hK _),side,side,Digits.row _ hj',Digits.column _ hj',
      Nat.zero_add,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

def index (N W k : ℕ) :=
  (k/W%N + N - lutRotation N W (k/W/N) (k%W)%N) % N

def negative (N W k : ℕ) :=
  decide ((index N W k + lutRotation N W (k/W/N) (k%W))%(2*N) ≥ N)

def contribution (W : ℕ) (f : ℕ → RR N K) (k : ℕ) := coefG (f (k%W)) (index N W k)

def terms (W : ℕ) (f : ℕ → RR N K) :=
  Route.pick h (W*N*W) (negative N W) (fun k => -contribution W f k) (contribution W f)

theorem value_terms (hK : 0 < K) {W r j : ℕ} (f : ℕ → RR N K) (hr : r < W) (i : Fin N)
    (hj : j < W) :
    (terms h W f).value ((r*N+i)*W+j) =
      (f j * sigmaE N K W r (monoX N ^ (2*N-j))).coeffs i := by
  rw [terms,Route.value_pick _ hK _ _ _ (Digits.within (Digits.within hr i.isLt) hj),
    rotation_eq,← coefG_val,shift_coeff _ _ i.isLt]
  simp only [negative,contribution,index,Digits.row _ hj,Digits.column _ hj,
    Digits.row _ i.isLt,Digits.column _ i.isLt,decide_eq_true_eq]

def table (b : ℕ) (f : ℕ → RR N K) : Checked l (List ℕ) :=
  let W := 2^b
  (terms h W f).bind fun z =>
    (reduce h (W*N) b (fun k j => z (k*W+j))).map fun out =>
      rlist N K W fun r => Route.scale (N := N) (K := K)
        (Negacyclic.ofCoeffs (fun i => out (r*N+i))) (K-b)

theorem value_table (b : ℕ) (f : ℕ → RR N K) :
    (table h b f).value = rlist N K (2^b) (lutc N K b f) := by
  simp only [table,Checked.value_bind,Checked.value_map]
  apply Route.same
  intro hK r hr
  rw [Route.scale_eq hK,lutc,mul_comm _ (gad N K _),gad]
  congr 1
  apply Negacyclic.ext
  funext i
  rw [Negacyclic.coeffs_ofCoeffs,value_reduce _ hK _ _ (Digits.within hr i.isLt),
    Negacyclic.coeffs_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j hj => value_terms _ hK _ hr _ (Finset.mem_range.mp hj)

def lookup (N K b : ℕ) (L : List ℕ) (mode : ℕ) : Checked l (List ℕ) :=
  let read := (Arrays.indexed L 0).get
  if mode = 0 then table h b (fun i => (mono N (read i) : RR N K))
  else table h b (fun i => ((read i : ℕ) : RR N K))

theorem value_lookup (N K b : ℕ) (L : List ℕ) (mode : ℕ) :
    (lookup h N K b L mode).value =
      rlist N K (2^b) (fun j => if mode = 0 then lutc N K b (fun i => monoX N ^ L.getD i 0) j
        else lutc N K b (fun i => ((L.getD i 0 : ℕ) : RR N K)) j) := by
  by_cases hm : mode = 0 <;> simp only [lookup,Arrays.indexed_eq,hm,↓reduceIte,value_table,monoX_pow]

end Lookup
end SigabaNeo.Lattices.GPU.Runtime
