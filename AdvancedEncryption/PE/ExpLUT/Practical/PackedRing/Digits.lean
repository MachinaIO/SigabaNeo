import PE.ExpLUT.Practical.PackedRing.Project

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
def mask (x : ℤ) (k : ℕ) : ℤ := ((x%2^32).toNat &&& (2^k-1) : ℕ)

def residue (x : ℤ) :=
  let r := mask x 12
  let h := (x-r).tdiv 4096
  if r > 2048 ∨ (r = 2048 ∧ mask h 1 = 1) then r-4096 else r

def quotient (x : ℤ) := (x-residue x).tdiv 4096

theorem residue_eq (x : ℤ) : residue x = Compact.step 4096 x := by
  have he : mask x 12 = x%4096 := by rw [mask,Nat.and_two_pow_sub_one_eq_mod];omega
  have hb (z : ℤ) : mask z 1 = z%2 := by rw [mask,Nat.and_two_pow_sub_one_eq_mod];omega
  simp only [residue,he,hb,show x-x%4096 = 4096*(x/4096) by omega,
    Int.mul_tdiv_cancel_left _ (by decide : (4096:ℤ) ≠ 0),Compact.step]
  split_ifs <;> omega

theorem quotient_eq : quotient = Compact.carry 4096 := by
  funext x
  have h := Compact.carry_eq 4096 x
  rw [quotient,residue_eq,show x-Compact.step 4096 x = 4096*Compact.carry 4096 x by omega,
    Int.mul_tdiv_cancel_left _ (by decide)]

theorem digit_ranges (x : ℤ) (hx : |x| < 2^23) :
    0 ≤ mask x 12 ∧ mask x 12 < 4096 ∧ |x-mask x 12| < 2^24 ∧
    |(x-mask x 12).tdiv 4096| ≤ 2048 ∧ |residue x| ≤ 2048 ∧
    |x-residue x| < 2^24 ∧ |quotient x| ≤ 2048 := by
  have he : mask x 12 = x%4096 := by rw [mask,Nat.and_two_pow_sub_one_eq_mod];omega
  have h := Compact.carry_eq 4096 x
  have hb := Compact.step_bound (b := 4096) (by decide) x
  rw [he,show x-x%4096 = 4096*(x/4096) by omega,Int.mul_tdiv_cancel_left _ (by decide),
    residue_eq,quotient_eq]
  simp only [abs_eq_max_neg] at *
  omega

theorem centered_val {y : ZMod t} (ht : Valid t) (hy : Rep t a y) :
    centered t a = y.valMinAbs := by
  let : NeZero t := ⟨(pos ht).ne'⟩
  rw [ZMod.valMinAbs_def_pos,hy.val,centered]
  split_ifs <;> omega

def signedDigit (x : Buffer) (d i : ℕ) : ℤ :=
  let t := calendar.qPrimes[d/2]?.getD 1
  residue (quotient^[d &&& 1] (centered t (x t i)))

def putSigned (m : ℕ) (z : ℤ) := (z + if z<0 then (m:ℤ) else 0).toNat

theorem putSigned_rep {z : ℤ} (_hm : Valid m) (hz : |z| < (m:ℤ)) :
    Rep m (putSigned m z) (z:ZMod m) := by
  rw [abs_lt] at hz
  unfold putSigned
  split
  · exact ⟨by omega,by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_add,
      Int.cast_natCast,ZMod.natCast_self,add_zero]⟩
  · exact ⟨by omega,by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),add_zero]⟩

def digits (x : Buffer) (d : ℕ) : Buffer := fun m i => putSigned m (signedDigit x d i)

variable {x : Buffer} {A : Compact.R calendar}

theorem Enc.signed (hx : Enc false x A) (hd : d < 30) (i : Fin calendar.n) :
    signedDigit x d i = Compact.digit calendar d A i := by
  let : NeZero calendar.q := q_zero
  let t := calendar.qPrimes[d/2]?.getD 1
  have ht : t ∈ calendar.qPrimes := by
    dsimp only [t]
    rw [List.getElem?_eq_getElem (show d/2 < calendar.qPrimes.length from (sourceTower d hd).isLt)]
    exact List.get_mem _ (sourceTower d hd)
  have h : Rep t (x t i) (ZMod.castHom (q_dvd ht) (ZMod t) (A i)) := hx _ ht i
  rw [ZMod.castHom_apply,ZMod.cast_eq_val] at h
  change residue (quotient^[d &&& 1] (centered t (x t i))) =
    Compact.step 4096 ((Compact.carry 4096)^[d%2] ((A i).val:ZMod t).valMinAbs)
  rw [residue_eq,quotient_eq,centered_val (q_valid ht) h,show d &&& 1 = d%2 from
    Nat.and_two_pow_sub_one_eq_mod d 1]

theorem Enc.digits (hx : Enc false x A) (hd : d < 30) :
    Enc false (PackedRing.digits x d) (Compact.dec calendar d A) := by
  intro m hm i
  change Rep m (putSigned m (signedDigit x d i))
    (ZMod.castHom (q_dvd hm) (ZMod m) (Compact.digit calendar d A i))
  rw [map_intCast,hx.signed hd i]
  have hb : |Compact.digit calendar d A i| ≤ 2048 := Compact.digit_bound calendar (by decide) d A i
  have := limits (q_valid hm)
  exact putSigned_rep (q_valid hm) (by omega)

theorem Enc.reconstructed (hx : Enc false x A) :
    (∀ d : Fin calendar.tau, Enc false (PackedRing.digits x d) (Compact.dec calendar d A)) ∧
    ∑ d : Fin calendar.tau, (crtWeight calendar d : ZMod calendar.q) • Compact.dec calendar d A = A :=
  ⟨fun d => hx.digits d.isLt,Compact.reconstruct_flat calendar_algOK A⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
