import PE.ExpLUT.Practical.PackedRing.Roots
import SigabaNeoStd.Lattices.Automorphism.Ring

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {S : Type} [CommRing S]

def ev (z : S) : Negacyclic S n →ₗ[S] S where
  toFun p := ∑ i : Fin n, p.coeffs i * z^i.val
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum,mul_assoc]

theorem ev_pow (hn : 0 < n) {z : S} (hz : z^n = -1) (j : ℕ) :
    ev z ((monoX n)^j) = z^j := by
  rw [monoX_pow_eq,map_smul]
  have hj := Nat.mod_lt j hn
  have hx : ev z ((monoX n)^(j%n)) = z^(j%n) := by
    change (∑ i : Fin n, ((monoX n : Negacyclic S n)^(j%n)).coeffs i * z^i.val) = _
    rw [Finset.sum_eq_single (⟨j%n,hj⟩ : Fin n)]
    · simp [coeffs_monoX_pow_of_lt hj]
    · intro i _ hi
      rw [coeffs_monoX_pow_of_lt hj,ite_eq_right (show i.val ≠ j%n from fun e => hi (Fin.ext e)),zero_mul]
    · simp
  rw [hx,smul_eq_mul,← hz,← pow_mul,← pow_add,add_comm,Nat.mod_add_div]

theorem ev_mul (hn : 0 < n) {z : S} (hz : z^n = -1) (a b : Negacyclic S n) :
    ev z (a*b) = ev z a * ev z b := by
  rw [eq_sum_monoX a,eq_sum_monoX b,Finset.sum_mul_sum,map_sum,map_sum,map_sum,
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_smul_comm,← pow_add,map_smul,map_smul,map_smul,
    ev_pow hn hz,ev_pow hn hz,ev_pow hn hz,pow_add]
  simp only [smul_eq_mul]
  ring

theorem ordinary {z : S} (hn : 0 < n) (hz : z^n = -1) (A B : Fin n → S) :
    (∑ i, negacyclicMul A B i * z^i.val) = (∑ i, A i * z^i.val) * ∑ i, B i * z^i.val := by
  simpa only [ev,LinearMap.coe_mk,AddHom.coe_mk,Negacyclic.coeffs_mul,
    Negacyclic.coeffs_ofCoeffs] using ev_mul hn hz (Negacyclic.ofCoeffs A) (Negacyclic.ofCoeffs B)

theorem ntt_mul (h : Valid m) (A B : Fin N → ZMod m) (s : ℕ) :
    nttAt (psi m:ZMod m) (negacyclicMul A B) s =
      nttAt (psi m:ZMod m) A s * nttAt (psi m:ZMod m) B s := by
  have hz : ((psi m:ZMod m)^slotExponent s N)^N = -1 := by
    rw [← pow_mul,mul_comm,pow_mul,primitive h]
    exact (show Odd (slotExponent s N) from ⟨_,rfl⟩).neg_one_pow
  unfold nttAt
  exact ordinary (by decide) hz A B

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
