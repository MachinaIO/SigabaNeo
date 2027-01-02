import SigabaNeoStd.Circuit.RingOps.Direct.Ports

/-! Schoolbook negacyclic convolution. Only the public summation indices
choose the coefficient pair and the sign. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n k m i j : Nat} {x : Bus} {a b : RR n k}

theorem negacyclic_term (a b : RR n k) (hi : i < n) (hj : j < n) :
    negaTerm n (coefG b) (coefG a) i j =
      if decide (j > i) then -(coefG a j * coefG b ((i+n-j)%n))
      else coefG a j * coefG b ((i+n-j)%n) := by
  by_cases h : j ≤ i
  · have e : (i+n-j)%n = i-j := by
      rw [show i+n-j = n+(i-j) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    rw [e,negaTerm,ite_eq_left h,decide_eq_false (by omega : ¬ j > i)]
    exact mul_comm _ _
  · rw [negaTerm,ite_eq_right h,decide_eq_true (by omega : j > i),
      Nat.mod_eq_of_lt (show i+n-j<n by omega),Nat.add_comm n i]
    exact congrArg Neg.neg (mul_comm _ _)

private def pairRoute (n k i : Nat) : Route := fun j =>
  let a := j/(2*k+1)
  let b := j%(2*k+1)
  if b = 0 then .lit (a > i) else if b ≤ k then .input (a*k+b-1)
  else .input ((n+(i+n-a)%n)*k + (b-k-1))

private theorem routed (ha : RingIn x 0 a) (hb : RingIn x (n*k) b)
    (hi : i < n) (hj : j < n) (y : Bus) :
    let t := append k y (Pin.read (Pin.read x ∘ pairRoute n k i) ∘ pins (j*(2*k+1)))
    t k = decide (j > i) ∧
    Raw ((wire (k+1)).run t) 0 (coefG a j) ∧
    Raw ((wire (k+1)).run t) k (coefG b ((i+n-j)%n)) := by
  dsimp only
  rw [pin_read]
  refine ⟨?_,(ha _ hj).map ?_,(hb _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).map ?_⟩
  · simp [append,pairRoute,Pin.read,Nat.mul_comm j (2*k+1)]
  · intro l hl
    rw [wire_at,Nat.zero_add,Nat.add_assoc,append_right,Function.comp_apply]
    simp only [pairRoute,div_word j (by omega : 1+l < 2*k+1),
      mod_word j (by omega : 1+l < 2*k+1),ite_eq_right (by omega : 1+l ≠ 0),
      ite_eq_left (by omega : 1+l ≤ k),Pin.read]
    congr 1
    omega
  · intro l hl
    rw [wire_at,Nat.add_assoc,append_right,Function.comp_apply]
    simp only [pairRoute,div_word j (by omega : 1+(k+l) < 2*k+1),
      mod_word j (by omega : 1+(k+l) < 2*k+1),ite_eq_right (by omega : 1+(k+l) ≠ 0),
      ite_eq_right (by omega : ¬ 1+(k+l) ≤ k),Pin.read,Nat.add_mul]
    congr 1
    omega

theorem product_at (ha : RingIn x 0 a) (hb : RingIn x (n*k) b) :
    RingAt ((convolution n k).run x) 0 (a*b) := by
  intro i hi
  rw [Nat.zero_add,mul_comm a b,coefG_of_lt _ hi,coeffs_mul_eq_sumG]
  have e : At ((fold n k (constant 0) (fun j => pins (j*(2*k+1)))
      (binary k (plusQ k) (wire 0)
        (seq (pair 1 (wire k) (seq (wire (k+1)) (timesQ k))) (signedQ k)))).run
      (Pin.read x ∘ pairRoute n k i)) 0
      (∑ j ∈ Finset.range n, negaTerm n (coefG b) (coefG a) i j) := by
    apply sum_at
    intro j hj y
    obtain ⟨sgn,h1,h2⟩ := routed ha hb hi hj y
    rw [seq_run,pair_run,seq_run,negacyclic_term a b hi hj,← sgn]
    have hprod := times_at h1 h2
    generalize ht : append k y _ = t at hprod ⊢
    have ht' : At (append 1 ((wire k).run t) ((timesQ k).run ((wire (k+1)).run t))) 1
        (coefG a j * coefG b ((i+n-j)%n)) :=
      hprod.map (by intro l hl;rw [append_right,Nat.zero_add])
    simpa only [append_left (by decide : 0<1),wire_at,Nat.add_zero] using signed_at ht'
  intro l hl
  rw [convolution,batch_at _ _ _ i hi l hl]
  exact e.bit l hl

theorem sum_ring_at (x : Bus) (a b : Nat → RR n k) (m : Nat)
    (ha : ∀ j < m, RingIn x (2*j*(n*k)) (a j))
    (hb : ∀ j < m, RingIn x ((2*j+1)*(n*k)) (b j)) :
    RingAt ((ringDot m n k).run x) 0 (∑ j ∈ Finset.range m, a j * b j) := by
  let r := n*k
  let route := fun j => pins (2*j*r)
  let body := seq (pair r (wire 0) (seq (wire r) (convolution n k)))
      (batch n k (fun i => append k (pins (i*k)) (pins (r+i*k))) (plusQ k))
  apply fold_invariant m r (constant 0) route body x
    (fun t y => RingAt y 0 (∑ j ∈ Finset.range t, a j * b j))
  · simp [RingAt,At,Holds,coefG_zero,constant_run]
  intro j hj y hy
  let z := Pin.read x ∘ route j
  have h1 : RingIn z 0 (a j) := (ha j hj).map (by intro i hi;rw [Nat.zero_add];rfl)
  have h2 : RingIn z r (b j) := (hb j hj).map (by
    intro i hi
    simp only [z,route,Function.comp_apply,pins,Pin.read,r,Nat.add_mul,Nat.one_mul,Nat.add_assoc])
  have ep := product_at h1 h2
  have e : (wire r).run (append r y z) = z := by
    funext i
    rw [wire_at,append_right]
  intro i hi
  dsimp only [body]
  rw [Nat.zero_add,Finset.sum_range_succ,coefG_add,seq_run,pair_run,wire_id,seq_run,e]
  let t := append r (append r y z) ((convolution n k).run z)
  let u := Pin.read t ∘ append k (pins (i*k)) (pins (r+i*k))
  have hA : At u 0 (coefG (∑ j' ∈ Finset.range j, a j' * b j') i) := (hy i hi).map (by
    intro l hl
    have hr : i*k+l < r := word_index hi hl
    simp only [u,t,Nat.zero_add,Function.comp_apply,append_left hl,pins,Pin.read,append_left hr])
  have hB : At u k (coefG (a j * b j) i) := (ep i hi).map (by
    intro l hl
    simp only [u,t,Function.comp_apply,append_right,pins,Pin.read,Nat.add_assoc,Nat.zero_add])
  intro l hl
  rw [batch_at _ _ _ i hi l hl]
  exact (plus_at hA hB).bit l hl

end SigabaNeo.Circuit.Direct.Kernels
