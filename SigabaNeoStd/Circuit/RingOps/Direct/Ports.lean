import SigabaNeoStd.Circuit.RingOps.Impl.ArithAdd
import SigabaNeoStd.Lattices.Algo.NegaG
import SigabaNeoStd.Circuit.Direct.Arrays

/-! From ordered coefficient wires to the ring ports of the specification. -/
namespace SigabaNeo.Circuit.Direct.Kernels

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Lattices.Algo.NegaG
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k n m j p : Nat} {x : Bus} {a : RR n k}

def RingAt (x : Bus) (p : Nat) {n k : Nat} (a : RR n k) :=
  ∀ i < n, At x (p+i*k) (coefG a i)

def RingIn (x : Bus) (p : Nat) {n k : Nat} (a : RR n k) :=
  ∀ i < n, Raw x (p+i*k) (coefG a i)

theorem RingAt.raw (hk : 0 < k) (h : RingAt x p a) : RingIn x p a :=
  fun _ hi => (h _ hi).raw hk

theorem RingIn.map {y : Bus} {q : Nat} (h : RingIn x p a)
    (f : ∀ i < n*k, y (q+i) = x (p+i)) : RingIn y q a := by
  intro i hi
  apply (h _ hi).map
  intro j hj
  rw [Nat.add_assoc,Nat.add_assoc,f _ (word_index hi hj)]

theorem RingAt.map {y : Bus} {q : Nat} (h : RingAt x p a)
    (f : ∀ i < n*k, y (q+i) = x (p+i)) : RingAt y q a := by
  intro i hi
  apply (h _ hi).map
  intro j hj
  rw [Nat.add_assoc,Nat.add_assoc,f _ (word_index hi hj)]

theorem RingAt.bit (h : RingAt x 0 a) (i : Nat) (hi : i < n) (j : Nat) (hj : j < k) :
    x (i*k+j) = (coefG a i).val.testBit j := by simpa using h i hi j hj

theorem coef_input (xs : List Nat) (r : Nat) (hi : j < n) :
    coefG (relems n k xs r) j = (xs.getD (r*n+j) 0 : Z k) := by
  rw [coefG_of_lt _ hi,ArithAddTM.coeffs_relems]

theorem read_ring {xs : List Nat} (hx : ∀ v ∈ xs, v < 2^k) (tail : Bus) (hj : j < m) :
    RingIn (portIn (m*n) k xs tail) (j*(n*k)) (relems n k xs j) := by
  intro i hi
  rw [coef_input _ _ hi,← Nat.mul_assoc,← Nat.add_mul]
  exact raw_in hx tail (word_index hj hi)

theorem read_right {xs : List Nat} (hx : ∀ v ∈ xs, v < 2^k) (tail : Bus) (hj : j < m)
    (l : Nat) (ys : List Nat) :
    RingIn (portIn (l*n) k ys (portIn (m*n) k xs tail)) ((l+j)*(n*k)) (relems n k xs j) := by
  apply (read_ring hx tail hj).map
  intro i hi
  rw [portIn,Nat.add_mul,← Nat.mul_assoc l n k,Nat.add_assoc,append_right]

theorem write_ring (h : RingAt x 0 a) : portOut n k x = rcoefs n k a := by
  apply portOut_eq (length_rcoefs _ _ _) (rcoefs_lt _ _ _)
  intro i hi j hj
  rw [Nat.zero_add,h.bit i hi j hj,coefG_of_lt _ hi]
  simp [rcoefs,List.getD,hi,Nat.testBit_mod_two_pow,hj]

theorem write_rings (f : Nat → RR n k)
    (h : ∀ r < m, ∀ i < n, At x ((r*n+i)*k) (coefG (f r) i)) :
    portOut (m*n) k x = rlist n k m f := by
  let v := fun j => (coefG (f (j/n)) (j%n)).val
  rw [ArithAddTM.rlist_eq _ _ _ _ (fun j => v j % 2^k) (by
    intro r i hi
    simp only [v,div_word r hi,mod_word r hi,coefG_of_lt _ hi])]
  apply portOut_map v
  apply by_word
  intro r hr i hi
  simp only [v,div_word r hi,mod_word r hi,Nat.zero_add]
  exact h r hr i hi

theorem write_blocks (f : Nat → RR n k)
    (h : ∀ r < m, RingAt x (r*(n*k)) (f r)) :
    portOut (m*n) k x = rlist n k m f := by
  apply write_rings
  intro r hr i hi
  rw [Nat.add_mul,Nat.mul_assoc]
  exact h r hr i hi

theorem kernel_RAdd : HasKernel RAdd 3 := by
  intro ps hl
  match ps,hl with
  | [m,n,k],_ =>
    refine ⟨⟨ringAdd (m*n) k false,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hx.1)
    have hu : ∀ a ∈ u, a < 2^k := (hx.2 _ List.mem_cons_self).2
    have hv : ∀ a ∈ v, a < 2^k := (hx.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    let x := portIn (m*n) k u (portIn (m*n) k v (stream cs))
    change some [portOut (m*n) k ((ringAdd (m*n) k false).run x)] =
      some [rlist n k m (fun r => relems n k u r + relems n k v r)]
    congr 2
    apply write_rings
    intro r hr i hi
    rw [coefG_add,coef_input _ _ hi,coef_input _ _ hi]
    have j := word_index hr hi
    apply ringAdd_at (x := x) false j (raw_in hu _ j)
    apply (raw_in hv (stream cs) j).map
    intro z hz
    unfold x
    rw [portIn,Nat.add_mul (m*n),Nat.add_assoc,append_right]

theorem kernel_RSub : HasKernel RSub 3 := by
  intro ps hl
  match ps,hl with
  | [m,n,k],_ =>
    refine ⟨⟨ringAdd (m*n) k true,none⟩,rfl,?_⟩
    intro xs cs hx _
    obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hx.1)
    have hu : ∀ a ∈ u, a < 2^k := (hx.2 _ List.mem_cons_self).2
    have hv : ∀ a ∈ v, a < 2^k := (hx.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    let x := portIn (m*n) k u (portIn (m*n) k v (stream cs))
    change some [portOut (m*n) k ((ringAdd (m*n) k true).run x)] =
      some [rlist n k m (fun r => relems n k u r - relems n k v r)]
    congr 2
    apply write_rings
    intro r hr i hi
    rw [coefG_sub,coef_input _ _ hi,coef_input _ _ hi]
    have j := word_index hr hi
    apply ringAdd_at (x := x) true j (raw_in hu _ j)
    apply (raw_in hv (stream cs) j).map
    intro z hz
    unfold x
    rw [portIn,Nat.add_mul (m*n),Nat.add_assoc,append_right]

end SigabaNeo.Circuit.Direct.Kernels
