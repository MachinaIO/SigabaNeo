import PE.ExpLUT.Practical.PackedRing.Flat
import SigabaNeoStd.Lattices.Decode

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
/-- Sign state in Ring::center<false>. -/
def signScan : List ℕ → Vec → Bool → Bool
  | [],_,s => s
  | t::l,v,s => signScan l (peel false v t) (if v t = 0 then s else decide (t/2 < v t))

def signOf (z : ℤ) (old : Bool) := if z = 0 then old else decide (z < 0)

theorem scan_step {z : ℤ} (h : Valid t) (ha : Rep t a (z:ZMod t)) (s : Bool) :
    signOf (Dc.nearest t z) (if a = 0 then s else decide (t/2 < a)) = signOf z s := by
  have hb := ha.fit
  have hh := centered_eq h ha
  rw [centered,Dc.centered_eq (odd h)] at hh
  have ht := pos h
  rcases lt_trichotomy (Dc.nearest t z) 0 with hn|hn|hn
  · have he := Int.mul_le_mul_of_nonneg_left (show Dc.nearest t z ≤ -1 by omega)
      (Int.natCast_nonneg t)
    rw [mul_neg_one] at he
    have hz : z < 0 := by split at hh <;> omega
    simp [signOf,hn,hz,hn.ne,hz.ne]
  · rw [hn,mul_zero,sub_zero] at hh
    rw [hn,signOf,ite_eq_left rfl,signOf]
    split_ifs <;> simp_all only [decide_eq_decide] <;> omega
  · have he := Int.mul_le_mul_of_nonneg_left (show 1 ≤ Dc.nearest t z by omega)
      (Int.natCast_nonneg t)
    rw [mul_one] at he
    have hz : 0 < z := by split at hh <;> omega
    simp [signOf,hn.ne',hz.ne',not_lt.mpr hn.le,not_lt.mpr hz.le]

theorem scan_fold {z : ℤ} {l : List ℕ} {v : Vec} (hl : Supported l)
    (hp : l.Pairwise (Precedes false)) (hv : Represents l v z) (s : Bool) :
    signOf (Dc.nearest l.prod z) (signScan l v s) = signOf z s := by
  rw [← Dc.nearest_fold l (fun t ht => odd (hl t ht))]
  induction l generalizing z v s with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨ht,hp⟩ := List.pairwise_cons.mp hp
    have hb := hv t (by simp)
    have hf := hl t (by simp)
    rw [List.foldl_cons,signScan]
    exact (ih (v := peel false v t) (z := Dc.nearest t z) (fun u hu => hl _ (by simp [hu])) hp
      (fun u hu => peel_nearest hf (hl _ (by simp [hu])) (ht u hu) (hv _ (by simp [hu])) hb)
      _).trans (scan_step hf hb s)

def sign (v : Vec) := signScan calendar.qPrimes v false
theorem sign_rep {z : ℤ} {v : Vec} (hv : Represents calendar.qPrimes v z)
    (hz : 2*|z| < (calendar.q:ℤ)) : sign v = decide (z < 0) := by
  have h := scan_fold (fun _ ht => q_valid ht) q_pair hv false
  rw [← Params.q,Dc.nearest_unique odd_q z 0 (by rw [mul_zero,sub_zero];exact hz)] at h
  by_cases he : z = 0
  · simpa [sign,signOf,he] using h
  · simpa [sign,signOf,he] using h

def double (v : Vec) : Vec := fun t => cut t (2*v t)
def decode (v : Vec) := sign v != sign (double v)

theorem double_rep {z r : ℤ} {v : Vec} (hv : Represents calendar.qPrimes v z)
    (hr : (2*z:ℤ) = r ∨ 2*z = r + calendar.q ∨ 2*z = r - calendar.q) :
    Represents calendar.qPrimes (double v) r := by
  intro t ht
  have h := hv t ht
  have hd := reduced (q_valid ht) (show 2*v t < 2*t by have := h.fit;omega)
  rw [Nat.cast_mul,h.eq,Nat.cast_ofNat,← Int.cast_ofNat,← Int.cast_mul] at hd
  have hq : (calendar.q:ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (q_dvd ht)
  rcases hr with e|e|e
  · rw [e] at hd;exact hd
  · rw [e,Int.cast_add,Int.cast_natCast,hq,add_zero] at hd;exact hd
  · rw [e,Int.cast_sub,Int.cast_natCast,hq,sub_zero] at hd;exact hd

theorem decode_rep {z : ℤ} {v : Vec} (hv : Represents calendar.qPrimes v z)
    (hz : 2*|z| < (calendar.q:ℤ)) : decode v = decide ((calendar.q:ℤ) ≤ 4*|z|) := by
  rw [decode,sign_rep hv hz]
  obtain ⟨k,hk⟩ := odd_q
  rw [abs_eq_max_neg] at *
  by_cases hp : (calendar.q:ℤ) ≤ 4*z
  · rw [sign_rep (double_rep (r := 2*z-calendar.q) hv (by omega)) (by rw [abs_eq_max_neg];omega)]
    simp [show ¬z < 0 by omega,show 2*z-(calendar.q:ℤ) < 0 by omega,show (calendar.q:ℤ) ≤ 4*max z (-z) by omega]
  by_cases hn : (calendar.q:ℤ) ≤ -4*z
  · rw [sign_rep (double_rep (r := 2*z+calendar.q) hv (by omega)) (by rw [abs_eq_max_neg];omega)]
    simp [show z < 0 by omega,show ¬2*z+(calendar.q:ℤ) < 0 by omega,show (calendar.q:ℤ) ≤ 4*max z (-z) by omega]
  rw [sign_rep (double_rep (r := 2*z) hv (.inl rfl)) (by rw [abs_eq_max_neg];omega)]
  simp [show 2*z < 0 ↔ z < 0 by omega,show ¬(calendar.q:ℤ) ≤ 4*max z (-z) by omega]

theorem Enc.decode {x : Buffer} {A : Compact.R calendar} (hx : Enc false x A) :
    PackedRing.decode (fun t => x t 0) = decodeZMod calendar.q (A ⟨0,by decide⟩) := by
  refine decode_rep ?_ (small_center (A ⟨0,by decide⟩))
  intro t ht
  rw [← rep_cast (q_dvd ht) _ (ZMod.coe_valMinAbs _)]
  exact hx t ht ⟨0,by decide⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
