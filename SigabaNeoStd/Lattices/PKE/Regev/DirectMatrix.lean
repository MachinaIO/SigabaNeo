import SigabaNeoStd.Lattices.PKE.Regev.Direct
import SigabaNeoStd.Circuit.PowerOfTwo.DirectMatrix

/-! # The direct kernel for the Regev masked dot product -/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.PowerOfTwo

open Circuit Circuit.Ops Circuit.Direct Circuit.Direct.Block
set_option autoImplicit false

theorem certified_maskDot (m w : Nat) : Certified MaskDot [m,w] := by
  refine ⟨⟨maskDot m w,none⟩,rfl,?_⟩
  intro xs cs hx _
  obtain ⟨b,r,v,rfl⟩ := List.length_eq_three.mp (show xs.length = 3 from hx.1)
  have hr : ∀ u ∈ r, u < 2 :=
    (hx.2 (pt "r" "m" 1,r) (List.mem_cons_of_mem _ List.mem_cons_self)).2
  have hv : ∀ u ∈ v, u < 2 :=
    (hx.2 (pt "mu" 1 1,v)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
  let t := portIn 1 1 v (stream cs)
  let u := portIn m 1 r t
  let x := portIn m w b u
  let z := sumRange m (fun i => r.getD i 0 * b.getD i 0) + v.headD 0 * (2^w/2)
  change some [[bits w (fun i => (maskDot m w).run x (0+0*w+i))]] = some [[z % 2^w]]
  rw [← bits_testBit w z]
  congr 3
  apply bits_eq
  intro i hi
  have h := maskDot_bit (m := m) (w := w)
    (fun j => b.getD j 0) (fun j => (r.getD j 0).testBit 0) ((v.getD 0 0).testBit 0) x
    (fun j hj _ hi => portIn_at _ _ hj hi)
    (by
      intro j hj
      rw [show x = append (m*w) (values w b) u from rfl,append_right]
      exact port_bit r _ hj)
    (by
      rw [show x = append (m*w) (values w b) u from rfl,append_right]
      simpa only [u,portIn,Nat.mul_one,Nat.add_zero] using
        (show append m (values 1 r) t (m+0) = _ from
          (append_right m 0).trans (port_bit v (stream cs) (by decide : 0 < 1)))) i hi
  simpa only [Nat.zero_add,Nat.zero_mul,z,List.headD_eq_getD,sumRange,bit_value hr,bit_value hv] using h

end SigabaNeo.Lattices.PKE.Regev
