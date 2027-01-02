import SigabaNeoStd.Circuit.RingOps.Direct.Ports

/-! Substitution by any public exponent. The sum also handles collisions
when different monomials have the same image. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k n i j r m : Nat} {x : Bus} {a : Z k}

private def contribution (n i e : Nat) (c : Z k) : Z k :=
  (if e%(2*n) = i then c else 0) - (if e%(2*n) = i+n then c else 0)

private theorem sign (hi : i < n) (e : Nat) (c : Z k) :
    contribution n i e c =
      if e%(2*n)%n = i then (if e%(2*n) ≥ n then -c else c) else 0 := by
  have h := Nat.mod_lt e (by omega : 0<2*n)
  unfold contribution
  by_cases h1 : e%(2*n) < n
  · rw [Nat.mod_eq_of_lt h1]
    simp [show e%(2*n) ≠ i+n by omega,Nat.not_le.mpr h1]
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ e%(2*n)),Nat.mod_eq_of_lt (by omega : e%(2*n)-n<n)]
    simp [show e%(2*n) ≠ i by omega,show e%(2*n)-n=i ↔ e%(2*n)=i+n by omega,
      Nat.le_of_not_lt h1]
    split <;> simp

private theorem aut_coeff (hi : i < n) (g : Nat) (f : RR n k) :
    coefG (aut n g f) i =
      ∑ j ∈ Finset.range n, contribution n i (g*j) (coefG f j) := by
  rw [coefG_of_lt _ hi,aut,Negacyclic.coeffs_ofCoeffs,autCoeffs,← Fin.sum_univ_eq_sum_range]
  simp only [coefG_val,contribution]

private theorem mask_at {y : Bus} (h : At y 0 a) (x : Bus) :
    At ((mask k).run (append 1 x y)) 0 (if x 0 then a else 0) := by
  intro i hi
  rw [Nat.zero_add,mask_bit _ i hi,append_left (by decide : 0<1),append_right,h.bit i hi]
  cases x 0 <;> simp

private def term (k : Nat) :=
  seq (pair 1 (wire k) (seq (pair 1 (wire (k+1)) (seq (wire (k+2)) (canon k)))
    (signedQ k))) (mask k)

private theorem term_at (hi : i < n) (e : Nat) (h : Raw x (k+2) a)
    (he : x k = decide (e%(2*n)%n = i)) (hs : x (k+1) = decide (e%(2*n) ≥ n)) :
    At ((term k).run x) 0 (contribution n i e a) := by
  have hc := canonical_word h
  have ha : At (append 1 ((wire (k+1)).run x) ((canon k).run ((wire (k+2)).run x))) 1 a := by
    apply hc.map
    intro l hl
    rw [append_right,Nat.zero_add]
    rfl
  have ht := mask_at (signed_at ha) ((wire k).run x)
  simp only [append_left (by decide : 0<1),wire_at,Nat.add_zero,he,hs,decide_eq_true_eq] at ht
  rw [sign hi]
  exact ht

private def route (n k g t : Nat) : Route := fun b =>
  let a := b/(k+2)
  let v := b%(k+2)
  let z := (g*a)%(2*n)
  if v = 0 then .lit (z%n = t%n)
  else if v = 1 then .lit (z ≥ n)
  else .input ((t/n*n+a)*k+(v-2))

private theorem one_term (g : Nat) (hi : i < n) (y : Bus)
    (h : Raw x ((r*n+j)*k) a) :
    let z := Pin.read x ∘ route n k g (r*n+i)
    At ((term k).run (append k y (Pin.read z ∘ pins (j*(k+2))))) 0
      (contribution n i (g*j) a) := by
  dsimp only
  apply term_at hi
  · apply h.map
    intro l hl
    rw [Nat.add_assoc k 2 l,append_right,pin_read]
    have hb : 2+l<k+2 := by omega
    simp only [Function.comp_apply,route,div_word j hb,mod_word j hb,div_word r hi,
      ite_eq_right (by omega : 2+l≠0),ite_eq_right (by omega : 2+l≠1),
      Nat.add_sub_cancel_left,Pin.read]
  · have hz := show 0 < k+2 by omega
    change append k _ _ (k+0) = _
    rw [append_right,pin_read]
    simp only [Function.comp_apply,route,div_word j hz,mod_word j hz,mod_word r hi,ite_true,Pin.read]
  · have ht := show 1 < k+2 by omega
    rw [append_right,pin_read]
    simp only [Function.comp_apply,route,div_word j ht,mod_word j ht,mod_word r hi,one_ne_zero,ite_false,ite_true,Pin.read]

theorem kernel_Aut : HasKernel Aut 6 := by
  intro ps hl
  match ps,hl with
  | [m,n,k,w,j,neg],_ =>
    refine ⟨⟨automorphism m n k w j neg,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hx.1)
    have hu : ∀ a ∈ u, a < 2^k := (hx.2 _ List.mem_cons_self).2
    let x := portIn (m*n) k u (stream cs)
    let g := gGen n w ^ expOf w j neg
    change some [portOut (m*n) k ((automorphism m n k w j neg).run x)] =
      some [rlist n k m fun r => aut n g (relems n k u r)]
    congr 2
    apply write_rings
    intro r hr i hi
    have e := sum_at n k (Pin.read x ∘ route n k g (r*n+i)) (fun j => pins (j*(k+2))) (term k)
      (fun j => contribution n i (g*j) (coefG (relems n k u r) j)) (by
        intro t ht y
        rw [coef_input _ _ ht]
        exact one_term g hi y (raw_in hu (stream cs) (word_index hr ht)))
    rw [aut_coeff hi]
    intro l hl
    rw [automorphism,batch_at _ _ _ _ (word_index hr hi) l hl]
    exact e.bit l hl

end SigabaNeo.Circuit.Direct.Kernels
