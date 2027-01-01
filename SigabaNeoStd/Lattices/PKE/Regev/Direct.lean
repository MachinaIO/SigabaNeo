import SigabaNeoStd.Circuit.Direct.Correct
import SigabaNeoStd.Circuit.Direct.Products
import SigabaNeoStd.Lattices.PKE.Regev.Component

/-! The direct decryption component agrees with the Regev specification
on all shaped inputs, including the zero-width and empty cases. -/
namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.PowerOfTwo
open Circuit Circuit.Ops Circuit.Direct Circuit.Direct.Block
set_option autoImplicit false

private theorem value_bit (w j i : Nat) (xs : List Nat) (hi : i < w) :
    values w xs (j*w+i) = (xs.getD j 0).testBit i := by
  rw [values,Nat.mul_comm j w,Nat.mul_add_div (by omega : 0 < w),Nat.div_eq_of_lt hi,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

theorem certified_decrypt (n w : Nat) : Certified Decrypt [n,w] := by
  refine ⟨⟨decrypt n w,none⟩,rfl,?_⟩
  intro xs cs hx hc
  have len : xs.length = 3 := hx.1
  obtain ⟨s,u,v,rfl⟩ := List.length_eq_three.mp len
  have hv := hx.2 (pt "v" 1 "w",v)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show v.length = 1 from hv.1)
  have ha : a < 2^w := hv.2 a List.mem_cons_self
  let x := append (n*w) (values w s) (append (n*w) (values w u)
    (append (1*w) (values w [a]) (fun i => cs.getD i false)))
  let d := sumRange n (fun j => s.getD j 0 * u.getD j 0) % 2^w
  change some [[((decrypt n w).run x 0).toNat + 2*0]] =
    some [[((a + (2^w-d) + 2^w/4)%2^w).testBit (w-1) |>.toNat]]
  have lt (j i : Nat) (hj : j < n) (hi : i < w) : j*w+i < n*w := by
    have h := Nat.mul_le_mul_right w hj
    rw [Nat.succ_mul] at h
    omega
  have e := decrypt_bit (n := n) (w := w) (fun j => s.getD j 0) (fun j => u.getD j 0) a x
    (by intro j hj i hi; simp [x,append,lt j i hj hi,value_bit w j i s hi])
    (by
      intro j hj i hi
      rw [Nat.add_mul,Nat.add_assoc]
      simp [x,append,show ¬ n*w+(j*w+i)<n*w by omega,lt j i hj hi,value_bit w j i u hi])
    (by
      intro i hi
      rw [Nat.mul_assoc,Nat.two_mul,Nat.add_assoc]
      simp [x,append,show ¬ n*w+(n*w+i)<n*w by omega,show ¬ n*w+i<n*w by omega,
        values,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi,hi]) ha
  rw [e,Nat.mul_zero,Nat.add_zero]
  rfl

end SigabaNeo.Lattices.PKE.Regev
