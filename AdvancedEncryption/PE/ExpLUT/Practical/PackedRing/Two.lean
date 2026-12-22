import PE.ExpLUT.Practical.PackedRing.Dot

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
/-- Two-tower signed reconstruction for peKeyGenLift. -/
abbrev q0 := 16580609
abbrev q1 := 16515073

theorem q01 : tower false 0 = q0 ∧ tower false 1 = q1 ∧ Valid q0 ∧ Valid q1 ∧
    q1 < q0 ∧ q0 < 2*q1 := by unfold Valid;decide +kernel

def magnitude (z : ℤ) := if z<0 then (2^64-(z%2^64).toNat)%2^64 else (z%2^64).toNat
def signed (m : ℕ) (z : ℤ) := let v := magnitude z % m; if z < 0 ∧ v ≠ 0 then m-v else v

theorem magnitude_eq {z : ℤ} (hz : -(2^63) ≤ z ∧ z < 2^63) :
    magnitude z = z.natAbs ∧ magnitude z < 2^64 := by
  unfold magnitude;split <;> omega

theorem signed_rep {z : ℤ} (hm : Valid m) (hz : -(2^63) ≤ z ∧ z < 2^63) :
    Rep m (signed m z) (z:ZMod m) := by
  simp only [signed,(magnitude_eq hz).1]
  have ht := Nat.mod_lt z.natAbs (pos hm)
  have he : ((z.natAbs%m:ℕ):ZMod m) = (|z|:ℤ) := by
    rw [ZMod.natCast_mod,← Int.natCast_natAbs,Int.cast_natCast]
  by_cases hn : z < 0
  · rw [abs_of_neg hn,Int.cast_neg] at he
    split
    · exact ⟨by omega,by rw [Nat.cast_sub ht.le,ZMod.natCast_self,he,zero_sub,neg_neg]⟩
    · have hh : z.natAbs%m = 0 := by omega
      rw [hh,Nat.cast_zero] at he
      exact ⟨ht,by rw [hh,Nat.cast_zero,← neg_neg (z:ZMod m),← he,neg_zero]⟩
  · rw [ite_eq_right (by tauto)]
    rw [abs_of_nonneg (by omega)] at he
    exact ⟨ht,he⟩

def correction (a b : ℕ) := mul64 q1 (minus q1 b (cut q1 a)) (inverse q1 q0)
def merge (a b : ℕ) := a + correction a b*q0
def lift2 (a b : ℕ) : ℤ :=
  let z := merge a b
  if z > q0*q1/2 then -((q0*q1-z:ℕ):ℤ) else z

theorem merge_rep {z : ℤ} (ha : Rep q0 a (z:ZMod q0)) (hb : Rep q1 b (z:ZMod q1)) :
    correction a b < q1 ∧ Rep (q0*q1) (merge a b) (z:ZMod (q0*q1)) := by
  obtain ⟨_,_,h₀,h₁,hlt,h2⟩ := q01
  have ht := coprime h₀ h₁ hlt.ne'
  have hk : Rep q1 (correction a b) (((z:ZMod q1)-a)*(q0:ZMod q1)⁻¹) :=
    (hb.minus (reduced h₁ (ha.fit.trans h2)) h₁).wide (inverse_rep h₁ ht) h₁
  have h₀' : ((merge a b:ℕ):ZMod q0) = z := by
    rw [merge,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero,ha.eq]
  have h₁' : ((merge a b:ℕ):ZMod q1) = z := by
    rw [merge,Nat.cast_add,Nat.cast_mul,hk.eq,mul_assoc,mul_comm ((q0:ZMod q1)⁻¹),
      ZMod.coe_mul_inv_eq_one _ ht,mul_one,add_sub_cancel]
  refine ⟨hk.fit,by unfold merge;have := ha.fit;have := hk.fit;unfold q0 q1 at *;omega,?_⟩
  rw [← Int.cast_natCast,ZMod.intCast_eq_intCast_iff,Nat.cast_mul,← Int.modEq_and_modEq_iff_modEq_mul
    (by simpa using ht : (q0:ℤ).natAbs.Coprime (q1:ℤ).natAbs)]
  rw [← ZMod.intCast_eq_intCast_iff,← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
  exact ⟨h₀',h₁'⟩

theorem lift2_eq {z : ℤ} (ha : Rep q0 a (z:ZMod q0)) (hb : Rep q1 b (z:ZMod q1)) :
    lift2 a b = (z:ZMod (q0*q1)).valMinAbs := by
  have h := (merge_rep ha hb).2
  rw [lift2,ZMod.valMinAbs_def_pos,h.val]
  have := h.fit
  split_ifs <;> omega

theorem lift2_exact {z : ℤ} (ha : Rep q0 a (z:ZMod q0)) (hb : Rep q1 b (z:ZMod q1))
    (hz : |z| ≤ 48*1000000*30*32768) : lift2 a b = z := by
  rw [lift2_eq ha hb]
  rw [abs_le] at hz
  exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by unfold q0 q1;omega,by unfold q0 q1;omega⟩

theorem correction_bound (hm : Valid m) (hn : Valid n) (he : n < m) (hf : m < 2*n)
    (ha : a < m) (hb : b < n) :
    mul64 n (minus n b (cut n a)) (inverse n m) < n :=
  (((show Rep n b (b:ZMod n) from ⟨hb,rfl⟩).minus (reduced hn (ha.trans hf)) hn).wide
    (inverse_rep hn (coprime hm hn he.ne')) hn).fit

theorem merge_range (ha : a < q0) (hk : k < q1) {x : ℤ} (hx : |x| < 2^61) :
    let u := a+k*q0
    let z : ℤ := if u > q0*q1/2 then -((q0*q1-u:ℕ):ℤ) else u
    u < 2^48 ∧ q0*q1 < 2^48 ∧ |z| < 2^47 ∧ |x+z| < 2^63 := by
  intro u z
  have hu : u < q0*q1 := by unfold u q0 q1 at *;omega
  have hz : |z| < 2^47 := by
    rw [abs_lt];unfold z;unfold q0 q1 at hu ⊢; split <;> omega
  refine ⟨hu.trans (by decide),by decide,hz,(abs_add_le x z).trans_lt ?_⟩
  omega

theorem lift2_range (ha : a < q0) (hb : b < q1) {x : ℤ} (hx : |x| < 2^61) :
    merge a b < 2^48 ∧ q0*q1 < 2^48 ∧ |lift2 a b| < 2^47 ∧ |x+lift2 a b| < 2^63 := by
  obtain ⟨_,_,h₀,h₁,hlt,h2⟩ := q01
  have hk : correction a b < q1 := correction_bound h₀ h₁ hlt h2 ha hb
  exact merge_range ha hk hx

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
