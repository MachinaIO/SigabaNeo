import SigabaNeoStd.Circuit.RingOps.Direct.LookupBase
import SigabaNeoStd.Circuit.RingOps.Impl.LutMath

/-! The lookup coefficients. The identity for substituting into a reduced
monomial needs no parity or coprimality hypothesis on the public generator. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k n w i j t : Nat} {x : Bus} {a : RR n k}

theorem rotation_eq (n k w j i : Nat) :
    sigmaE n k w j (monoX n ^ (2*n-i)) = monoX n ^ lutRotation n w j i := by
  rw [sigmaE,LutMath.aut_monoX_pow_gen]
  rfl

private theorem contribution_at (w j : Nat) (ht : t < n)
    (h : RingAt x (i*(n*k)) a) (y : Bus) :
    let src := Pin.read x ∘ lutRoute n k w (j*n+t)
    let z := append k y (Pin.read src ∘ pins (i*(k+1)))
    At ((seq (wire k) (signedQ k)).run z) 0 (coefG (a * monoX n ^ lutRotation n w j i) t) := by
  let e := lutRotation n w j i
  let u := (t+n-e%n)%n
  let src := Pin.read x ∘ lutRoute n k w (j*n+t)
  let z := append k y (Pin.read src ∘ pins (i*(k+1)))
  have hu : u<n := Nat.mod_lt _ (Nat.zero_lt_of_lt ht)
  have ha : At ((wire k).run z) 1 (coefG a u) := by
    refine (h u hu).map ?_
    intro l hl
    have hw : 1+l < k+1 := by omega
    simp only [wire_at,z,append_right,pin_read,src,Function.comp_apply,lutRoute,
      div_word i hw,mod_word i hw,div_word j ht,mod_word j ht,
      ite_eq_right (by omega : 1+l≠0),Pin.read]
    change x (i*(n*k)+u*k+(1+l)-1) = _
    congr 1
    omega
  have hs : (wire k).run z 0 = decide ((u+e)%(2*n) ≥ n) := by
    have hw : 0 < k+1 := by omega
    simp only [wire_at,z,append_right,pin_read,src,Function.comp_apply,lutRoute,
      div_word i hw,mod_word i hw,div_word j ht,mod_word j ht,ite_true,Pin.read]
    rw [Nat.add_comm u e]
  have he := signed_at ha
  simp only [hs,decide_eq_true_eq] at he
  rw [shift_coeff a _ ht]
  exact he

private theorem lut_value (b j : Nat) (f : Nat → RR n k) (ht : t < n) :
    coefG (lutc n k b f j) t = (∑ i ∈ Finset.range (2^b),
      coefG (f i * monoX n ^ lutRotation n (2^b) j i) t) * 2^(k-b) := by
  rw [coefG_of_lt _ ht,lutc,← Algebra.smul_def,Negacyclic.coeffs_smul,Pi.smul_apply,
    smul_eq_mul,mul_comm,Negacyclic.coeffs_sum,Finset.sum_apply]
  simp only [coefG_of_lt _ ht,rotation_eq]

theorem lut_at (b j : Nat) (f : Nat → RR n k) (ht : t < n)
    (h : ∀ i < 2^b, RingAt x (i*(n*k)) (f i)) :
    let term := seq (wire k) (signedQ k)
    let sum := fold (2^b) k (constant 0) (fun i => pins (i*(k+1)))
      (binary k (plusQ k) (wire 0) term)
    let src := Pin.read x ∘ lutRoute n k (2^b) (j*n+t)
    At ((seq sum (wires fun i => .input ((i+k-(k-b)%k)%k))).run src) 0
      (coefG (lutc n k b f j) t) := by
  have total := sum_at (2^b) k (Pin.read x ∘ lutRoute n k (2^b) (j*n+t))
    (fun i => pins (i*(k+1))) (seq (wire k) (signedQ k))
    (fun i => coefG (f i * monoX n ^ lutRotation n (2^b) j i) t)
    (fun i hi => contribution_at (2^b) j ht (h i hi))
  dsimp only
  intro l hl
  have hk := Nat.zero_lt_of_lt hl
  rw [Nat.zero_add,lut_value _ _ _ ht,pow_residue (k-b),rotate_bit _ (Nat.mod_lt _ hk).le hl]
  exact total.bit _ (Nat.mod_lt _ hk)

theorem kernel_LutCoefs : HasKernel LutCoefs 4 := by
  intro ps hl
  match ps,hl with
  | [n,k,b,e],_ =>
    refine ⟨⟨lutCoefs n k b e,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hx.1)
    obtain ⟨md,rfl⟩ := List.length_eq_one_iff.mp
      (show v.length = 1 from (hx.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1)
    have hu : ∀ a ∈ u, a < 2^e := (hx.2 _ List.mem_cons_self).2
    have hm : md < 2 := (hx.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).2 _ List.mem_cons_self
    let x := portIn (2^b) e u (portIn 1 1 [md] (stream cs))
    change some [portOut (2^b*n) k ((lutCoefs n k b e).run x)] =
      some [rlist n k (2^b) fun j => if md = 0 then
        lutc n k b (fun i => monoX n ^ u.getD i 0) j
        else lutc n k b (fun i => (u.getD i 0 : RR n k)) j]
    congr 2
    apply write_rings
    intro j hj t ht
    have entry := lut_at b j (fun i => tableValue n k md (u.getD i 0)) ht
      (fun i hi => lut_input (stream cs) hu hi md hm)
    intro l hl
    rw [lutCoefs,seq_run,batch_at _ _ _ _ (word_index hj ht) l hl]
    have he := entry.bit l hl
    by_cases h : md = 0
    · simp only [tableValue,ite_eq_left h] at he ⊢
      exact he
    · simp only [tableValue,ite_eq_right h] at he ⊢
      exact he

end SigabaNeo.Circuit.Direct.Kernels
