import SigabaNeoStd.Circuit.RingOps.Direct.Convolution

/-! Matrix and vector products. A batch selects one output ring element,
then the dot-product fold consumes consecutive pairs from its routed inputs. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n k m d p j : Nat} {x : Bus} {a : RR n k}

theorem batch_ring {route : Nat → Route} {body : Block} (hj : j < m)
    (h : RingAt (body.run (Pin.read x ∘ route j)) 0 a) :
    RingAt ((batch m (n*k) route body).run x) (j*(n*k)) a := by
  apply h.map
  intro i hi
  rw [batch_at _ _ _ j hj i hi,Nat.zero_add]

private def pairsR (r : Nat) (u v : Nat → Nat) : Route := fun i =>
  .input ((if i/r%2 = 0 then u (i/r/2) else v (i/r/2))*r+i%r)

theorem dot_at (x : Bus) (a b : Nat → RR n k) (d : Nat) (u v : Nat → Nat)
    (ha : ∀ t < d, RingIn x (u t*(n*k)) (a t))
    (hb : ∀ t < d, RingIn x (v t*(n*k)) (b t)) :
    RingAt ((ringDot d n k).run (Pin.read x ∘ pairsR (n*k) u v)) 0
      (∑ j ∈ Finset.range d, a j * b j) := by
  apply sum_ring_at
  · intro t ht
    refine (ha t ht).map ?_
    intro i hi
    simp only [Function.comp_apply,pairsR,div_word _ hi,mod_word _ hi,Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),ite_true,Pin.read]
  · intro t ht
    refine (hb t ht).map ?_
    intro i hi
    simp only [Function.comp_apply,pairsR,div_word _ hi,mod_word _ hi,
      Nat.mul_add_mod,Nat.mul_add_div (by decide : 0 < 2),Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,one_ne_zero,ite_false,Pin.read]

theorem kernel_MatMulT : HasKernel MatMulT 5 := by
  intro ps hl
  match ps,hl with
  | [m,d,p,n,k],_ =>
    refine ⟨⟨matMulT m d p n k,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hx.1)
    have hu : ∀ a ∈ u, a < 2^k := (hx.2 _ List.mem_cons_self).2
    have hv : ∀ a ∈ v, a < 2^k := (hx.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    let tail := portIn (p*d*n) k v (stream cs)
    let x := portIn (m*d*n) k u tail
    change some [portOut (m*p*n) k ((matMulT m d p n k).run x)] =
      some [rlist n k (m*p) fun j => ∑ t ∈ Finset.range d,
        relems n k u (j/p*d+t) * relems n k v (j%p*d+t)]
    congr 2
    apply write_blocks
    intro j hj
    rw [matMulT]
    apply batch_ring hj
    have hp : 0 < p := Nat.pos_of_ne_zero (by intro e;rw [e,Nat.mul_zero] at hj;omega)
    exact dot_at x (fun t => relems n k u (j/p*d+t)) (fun t => relems n k v (j%p*d+t))
      d (fun t => j/p*d+t) (fun t => m*d+j%p*d+t)
      (fun _ ht => read_ring hu tail (word_index ((Nat.div_lt_iff_lt_mul hp).mpr hj) ht))
      (by
        intro t ht
        rw [Nat.add_assoc (m*d)]
        exact read_right hv (stream cs) (word_index (Nat.mod_lt j hp) ht) (m*d) u)

theorem kernel_VecMat : HasKernel VecMat 4 := by
  intro ps hl
  match ps,hl with
  | [m,d,n,k],_ =>
    refine ⟨⟨vecMat m d n k,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hx.1)
    have hu : ∀ a ∈ u, a < 2^k := (hx.2 _ List.mem_cons_self).2
    have hv : ∀ a ∈ v, a < 2^k := (hx.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    let tail := portIn (m*d*n) k v (stream cs)
    let x := portIn (m*n) k u tail
    change some [portOut (d*n) k ((vecMat m d n k).run x)] =
      some [rlist n k d fun j => ∑ t ∈ Finset.range m, relems n k u t * relems n k v (t*d+j)]
    congr 2
    apply write_blocks
    intro j hj
    rw [vecMat]
    apply batch_ring hj
    exact dot_at x (relems n k u) (fun t => relems n k v (t*d+j)) m (fun t => t) (fun t => m+t*d+j)
      (fun _ ht => read_ring hu tail ht) (by
        intro t ht
        rw [Nat.add_assoc m]
        exact read_right hv (stream cs) (word_index ht hj) m u)

end SigabaNeo.Circuit.Direct.Kernels
