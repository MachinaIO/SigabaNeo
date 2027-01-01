import SigabaNeoStd.Circuit.Direct.Codec
import SigabaNeoStd.Circuit.Direct.Matrix
import SigabaNeoStd.Circuit.Direct.Correct
import SigabaNeoStd.Circuit.PowerOfTwo.Component

/-! # Direct matrix kernels on little-endian slices, including empty dimensions and width zero -/

namespace SigabaNeo.Circuit.PowerOfTwo

open Circuit Circuit.Ops Circuit.Direct Circuit.Direct.Block
set_option autoImplicit false

theorem bit_value {xs : List Nat} (h : ∀ v ∈ xs, v < 2) (j : Nat) :
    ((xs.getD j 0).testBit 0).toNat = xs.getD j 0 := by
  by_cases hl : j < xs.length
  · have hv := h xs[j] (List.getElem_mem hl)
    simp only [List.getD,List.getElem?_eq_getElem hl,Option.getD_some]
    generalize xs[j] = v at *
    interval_cases v <;> rfl
  · simp [List.getD,hl]

theorem port_bit {n j : Nat} (xs : List Nat) (tail : Bus) (hj : j < n) :
    portIn n 1 xs tail j = (xs.getD j 0).testBit 0 := by
  simpa only [Nat.mul_one,Nat.add_zero] using
    (portIn_at xs tail hj (by decide : 0 < 1))

theorem certified_matVec (m n w : Nat) : Certified MatVec [m,n,w] := by
  refine ⟨⟨matVec m n w,none⟩,rfl,?_⟩
  intro xs cs hx _
  obtain ⟨a,s,e,rfl⟩ := List.length_eq_three.mp (show xs.length = 3 from hx.1)
  let t := portIn m w e (stream cs)
  let u := portIn n w s t
  let x := portIn (m*n) w a u
  change some [portOut m w ((matVec m n w).run x)] = some [(List.range m).map fun j =>
    (e.getD j 0 + sumRange n (fun i => a.getD (j*n+i) 0 * s.getD i 0)) % 2^w]
  congr 2
  apply portOut_map (fun j => e.getD j 0 + sumRange n (fun i => a.getD (j*n+i) 0 * s.getD i 0))
  intro j hj i hi
  rw [Nat.zero_add]
  refine matVec_bit (fun j k => a.getD (j*n+k) 0) (fun i => s.getD i 0) (fun j => e.getD j 0)
    x ?_ ?_ ?_ j hj i hi
  · intro r hr k hk t ht
    exact portIn_at _ _ (word_index hr hk) ht
  · intro k hk b hb
    rw [Nat.add_mul,Nat.add_assoc,show x = append (m*n*w) (values w a) u from rfl,
      append_right]
    exact portIn_at s t hk hb
  · intro r hr b hb
    rw [Nat.add_mul,Nat.add_mul,Nat.add_assoc,Nat.add_assoc,
      show x = append (m*n*w) (values w a) u from rfl,append_right,
      show u = append (n*w) (values w s) t from rfl,append_right]
    exact portIn_at e _ hr hb

theorem certified_tMatVec (m n w : Nat) : Certified TMatVec [m,n,w] := by
  refine ⟨⟨tMatVec m n w,none⟩,rfl,?_⟩
  intro xs cs hx _
  obtain ⟨a,r,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hx.1)
  have hr : ∀ v ∈ r, v < 2 :=
    (hx.2 (pt "r" "m" 1,r) (List.mem_cons_of_mem _ List.mem_cons_self)).2
  let t := portIn m 1 r (stream cs)
  let x := portIn (m*n) w a t
  change some [portOut n w ((tMatVec m n w).run x)] = some [(List.range n).map fun j =>
    sumRange m (fun i => r.getD i 0 * a.getD (i*n+j) 0) % 2^w]
  congr 2
  apply portOut_map (fun j => sumRange m (fun i => r.getD i 0 * a.getD (i*n+j) 0))
  intro k hk i hi
  have h := tMatVec_bit (m := m) (n := n) (w := w)
    (fun j k => a.getD (j*n+k) 0) (fun j => (r.getD j 0).testBit 0) x
    (fun _ hj _ hk _ hi => portIn_at _ _ (word_index hj hk) hi)
    (by
      intro j hj
      rw [show x = append (m*n*w) (values w a) t from rfl,append_right]
      exact port_bit r _ hj) k hk i hi
  simpa only [Nat.zero_add,sumRange,bit_value hr] using h

end SigabaNeo.Circuit.PowerOfTwo
