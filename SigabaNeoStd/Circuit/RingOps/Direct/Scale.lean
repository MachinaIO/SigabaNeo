import SigabaNeoStd.Circuit.RingOps.Direct.Products
import SigabaNeoStd.Circuit.Direct.Rotation

/-! Compute each product once, then fan the result out to k different
bit permutations. No multiplier is repeated for a gadget column. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {m n k t : Nat} {x : Bus}

private def productRows (m n k : Nat) :=
  batch (m*2) (n*k) (fun i => append (n*k) (pins (i/2*(n*k))) (pins ((m+i%2)*(n*k))))
    (convolution n k)

private theorem productRows_at {u v : List Nat} (tail : Bus)
    (hu : ∀ a ∈ u, a < 2^k) (hv : ∀ a ∈ v, a < 2^k) (ht : t < m*2) :
    let x := portIn (m*n) k u (portIn (2*n) k v tail)
    RingAt ((productRows m n k).run x) (t*(n*k))
      (relems n k u (t/2) * relems n k v (t%2)) := by
  apply batch_ring ht
  apply product_at
  · apply (read_ring hu (portIn (2*n) k v tail) ((Nat.div_lt_iff_lt_mul (by decide)).mpr ht)).map
    intro i hi
    rw [Nat.zero_add,Function.comp_apply,append_left hi]
    rfl
  · apply (read_right hv tail (Nat.mod_lt t (by decide : 0 < 2)) m u).map
    intro i hi
    rw [Function.comp_apply,append_right]
    rfl

theorem scale_bit (a : RR n k) (b : Nat) {i : Nat} (hi : i < n) :
    coefG (a * gad n k b) i = coefG a i * 2^b := by
  rw [gad,mul_comm,← Algebra.smul_def,coefG_of_lt _ hi,coefG_of_lt _ hi,
    Negacyclic.coeffs_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

private theorem scale_route (a : RR n k) (h : RingAt x (t/k*(n*k)) a) :
    RingAt ((wires fun l => .input (l/(n*k)/k*(n*k) + l%(n*k)/k*k +
      (l%k+k-l/(n*k)%k)%k)).run x) (t*(n*k)) (a * gad n k (t%k)) := by
  intro i hi j hj
  have hk := Nat.zero_lt_of_lt hj
  have hl := word_index hi hj
  have hm : (t*(n*k)+(i*k+j))%k = j := by
    rw [← Nat.add_assoc,← Nat.mul_assoc,← Nat.add_mul,mod_word _ hj]
  rw [scale_bit _ _ hi,rotate_bit _ (Nat.mod_lt t hk).le hj,wires_run,Function.comp_apply,
    Nat.add_assoc (t*(n*k))]
  simp only [div_word _ hl,mod_word _ hl,div_word _ hj,hm,Pin.read]
  exact h i hi _ (Nat.mod_lt _ hk)

theorem kernel_ScaleG : HasKernel ScaleG 3 := by
  intro ps hl
  match ps,hl with
  | [m,n,k],_ =>
    refine ⟨⟨scaleG m n k,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hx.1)
    have hu : ∀ a ∈ u, a < 2^k := (hx.2 _ List.mem_cons_self).2
    have hv : ∀ a ∈ v, a < 2^k := (hx.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    let x := portIn (m*n) k u (portIn (2*n) k v (stream cs))
    change some [portOut (m*(2*k)*n) k ((scaleG m n k).run x)] =
      some [rlist n k (m*(2*k)) fun t =>
        relems n k u (t/(2*k)) * relems n k v (t%(2*k)/k) * gad n k (t%k)]
    congr 2
    apply write_blocks
    intro t ht
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro e;simp [e] at ht)
    rw [← Nat.mul_assoc] at ht
    have hp := productRows_at (n := n) (stream cs) hu hv ((Nat.div_lt_iff_lt_mul hk).mpr ht)
    rw [Nat.mod_mul_left_div_self,Nat.mul_comm 2 k,← Nat.div_div_eq_div_mul]
    exact scale_route (t := t) _ hp

end SigabaNeo.Circuit.Direct.Kernels
