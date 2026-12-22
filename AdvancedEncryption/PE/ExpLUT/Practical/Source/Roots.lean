import PE.ExpLUT.Practical.StabilityChecks

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

/-! Integer and real interval certificates for the two half-angle recurrences.
All endpoint inequalities are rational and checked by the kernel. -/

theorem rounded (x : ℝ) (k r : ℕ)
    (hx : (k:ℝ) ≤ x/2 * 2^64) (hu : x/2 * 2^64 < k+1)
    (hl : r^2 ≤ k*2^64) (hr : k*2^64 < (r+1)^2) : half x = r / 2^64 := by
  have h : quantize 64 (x/2) = decode 64 k := by
    unfold quantize trunc
    rw [ite_eq_left (by exact le_trans (Nat.cast_nonneg k) hx)]
    congr 1
    exact Int.floor_eq_iff.mpr (by push_cast; exact ⟨hx, hu⟩)
  unfold half
  rw [h, root_decode, sqrtRaw, isqrt_eq, ← (Nat.eq_sqrt'.mpr ⟨hl, hr⟩)]
  simp [decode]

def Range (d : ℕ) (c l h : ℝ) : Prop :=
  (primitive d).re = c ∧ l ≤ Real.cos (angle d) ∧ Real.cos (angle d) ≤ h

theorem start : Range 0 0 0 0 := by simp [Range, primitive, angle]

theorem advance (d : ℕ) {c l h : ℝ} (st : Range d c l h)
    (k m r t : ℕ) {a b u v : ℝ}
    (hk : (k:ℝ) ≤ (1+c)/2*2^64) (hk' : (1+c)/2*2^64 < k+1)
    (hr : r^2 ≤ k*2^64) (hr' : k*2^64 < (r+1)^2)
    (hm : (m:ℝ) ≤ (1-c)/2*2^64) (hm' : (1-c)/2*2^64 < m+1)
    (ht : t^2 ≤ m*2^64) (ht' : m*2^64 < (t+1)^2)
    (ha : a^2 ≤ (1+l)/2) (hb : (1+h)/2 ≤ b^2) (bp : 0 ≤ b)
    (hu : u^2 ≤ (1-h)/2) (hv : (1-l)/2 ≤ v^2) (vp : 0 ≤ v) :
    Range (d+1) (r/2^64) a b ∧ (primitive (d+1)).im = t/2^64 ∧
    u ≤ Real.sin (angle (d+1)) ∧ Real.sin (angle (d+1)) ≤ v := by
  have hp : 0 ≤ angle d := by unfold angle; positivity
  have hq : angle d ≤ Real.pi/2 := mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
  have he : angle (d+1) = angle d / 2 := by unfold angle; rw [pow_succ]; ring
  simp only [Range, primitive, st.1, he, Real.cos_half (by linarith : -Real.pi ≤ angle d)
    (by linarith : angle d ≤ Real.pi), Real.sin_half_eq_sqrt hp (by linarith : angle d ≤ 2 * Real.pi)]
  refine ⟨⟨rounded _ _ _ hk hk' hr hr', Real.le_sqrt_of_sq_le ?_,
    Real.sqrt_le_iff.mpr ⟨bp, ?_⟩⟩, rounded _ _ _ hm hm' ht ht',
    Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.mpr ⟨vp, ?_⟩⟩ <;> linarith [st.2.1,st.2.2]
theorem step1 : Range 1 ((13043817825332782212:ℕ)/2^64) (707106781186547524400844362102/10^30) (707106781186547524400844362107/10^30) ∧
    (primitive 1).im = (13043817825332782212:ℕ)/2^64 ∧
    707106781186547524400844262104/10^30 ≤ Real.sin (angle 1) ∧ Real.sin (angle 1) ≤ 707106781186547524400844462105/10^30 := by
  apply advance 0 start 9223372036854775808 9223372036854775808 13043817825332782212 13043817825332782212 <;> norm_num

theorem step2 : Range 2 ((17042569291174129989:ℕ)/2^64) (923879532511286756128183189394/10^30) (923879532511286756128183189399/10^30) ∧
    (primitive 2).im = (7059263338087549766:ℕ)/2^64 ∧
    382683432365089771728459884030/10^30 ≤ Real.sin (angle 2) ∧ Real.sin (angle 2) ≤ 382683432365089771728460084031/10^30 := by
  apply advance 1 step1.1 15745280949521166914 2701463124188384702 17042569291174129989 7059263338087549766 <;> norm_num

theorem step3 : Range 3 ((18092295058859852117:ℕ)/2^64) (980785280403230449126182236132/10^30) (980785280403230449126182236137/10^30) ∧
    (primitive 3).im = (3598781241489102187:ℕ)/2^64 ∧
    195090322016128267848284768477/10^30 ≤ Real.sin (angle 3) ∧ Real.sin (angle 3) ≤ 195090322016128267848284968478/10^30 := by
  apply advance 2 step2.1 17744656682441840802 702087391267710813 18092295058859852117 3598781241489102187 <;> norm_num

theorem step4 : Range 4 ((18357917958986607855:ℕ)/2^64) (995184726672196886244836953107/10^30) (995184726672196886244836953112/10^30) ∧
    (primitive 4).im = (1808097102496279522:ℕ)/2^64 ∧
    98017140329560601994195463888/10^30 ≤ Real.sin (angle 4) ∧ Real.sin (angle 4) ≤ 98017140329560601994195663889/10^30 := by
  apply advance 3 step3.1 18269519566284701866 177224507424849749 18357917958986607855 1808097102496279522 <;> norm_num

theorem step5 : Range 5 ((18424524162600791836:ℕ)/2^64) (998795456205172392714771604757/10^30) (998795456205172392714771604762/10^30) ∧
    (primitive 5).im = (905138830610008564:ℕ)/2^64 ∧
    49067674327418014254954876942/10^30 ≤ Real.sin (angle 5) ∧ Real.sin (angle 5) ≤ 49067674327418014254955076943/10^30 := by
  apply advance 4 step4.1 18402331016348079735 44413057361471880 18424524162600791836 905138830610008564 <;> norm_num

theorem step6 : Range 6 ((18441188259278644697:ℕ)/2^64) (999698818696204220115765649664/10^30) (999698818696204220115765649669/10^30) ∧
    (primitive 6).im = (452705761816584075:ℕ)/2^64 ∧
    24541228522912288031734429459/10^30 ≤ Real.sin (angle 6) ∧ Real.sin (angle 6) ≤ 24541228522912288031734629460/10^30 := by
  apply advance 5 step5.1 18435634118155171726 11109955554379890 18441188259278644697 452705761816584075 <;> norm_num

theorem step7 : Range 7 ((18445355067807029947:ℕ)/2^64) (999924701839144540921646491194/10^30) (999924701839144540921646491199/10^30) ∧
    (primitive 7).im = (226369926147403903:ℕ)/2^64 ∧
    12271538285719926079408161951/10^30 ≤ Real.sin (angle 7) ∧ Real.sin (angle 7) ≤ 12271538285719926079408361952/10^30 := by
  apply advance 6 step6.1 18443966166494098156 2777907215453459 18445355067807029947 226369926147403903 <;> norm_num

theorem step8 : Range 8 ((18446396818965434986:ℕ)/2^64) (999981175282601142656990437726/10^30) (999981175282601142656990437731/10^30) ∧
    (primitive 8).im = (113187093788755717:ℕ)/2^64 ∧
    6135884649154475359640134590/10^30 ≤ Real.sin (angle 8) ∧ Real.sin (angle 8) ≤ 6135884649154475359640334591/10^30 := by
  apply advance 7 step7.1 18446049570758290781 694502951260834 18446396818965434986 113187093788755717 <;> norm_num

theorem step9 : Range 9 ((18446657259819241108:ℕ)/2^64) (999995293809576171511580125698/10^30) (999995293809576171511580125703/10^30) ∧
    (primitive 9).im = (56593813235639861:ℕ)/2^64 ∧
    3067956762965976270145265490/10^30 ≤ Real.sin (angle 9) ∧ Real.sin (angle 9) ≤ 3067956762965976270145465491/10^30 := by
  apply advance 8 step8.1 18446570446337493301 173627372058315 18446657259819241108 56593813235639861 <;> norm_num

theorem step10 : Range 10 ((18446722370224206389:ℕ)/2^64) (999998823451701909929025710169/10^30) (999998823451701909929025710174/10^30) ∧
    (primitive 10).im = (28296939910536567:ℕ)/2^64 ∧
    1533980186284765612303597150/10^30 ≤ Real.sin (angle 10) ∧ Real.sin (angle 10) ≤ 1533980186284765612303797151/10^30 := by
  apply advance 9 step9.1 18446700666764396362 43406945155254 18446722370224206389 28296939910536567 <;> norm_num

theorem step11 : Range 11 ((18446738647837417333:ℕ)/2^64) (999999705862882219160228217736/10^30) (999999705862882219160228217741/10^30) ∧
    (primitive 11).im = (14148474116859560:ℕ)/2^64 ∧
    766990318742704526938468357/10^30 ≤ Real.sin (angle 11) ∧ Real.sin (angle 11) ≤ 766990318742704526938668358/10^30 := by
  apply advance 10 step10.1 18446733221966879002 10851742672613 18446738647837417333 14148474116859560 <;> norm_num

theorem step12 : Range 12 ((18446742717241468171:ℕ)/2^64) (999999926465717851144731480705/10^30) (999999926465717851144731480710/10^30) ∧
    (primitive 12).im = (7074237578628960:ℕ)/2^64 ∧
    383495187571395589072361681/10^30 ≤ Real.sin (angle 12) ∧ Real.sin (angle 12) ≤ 383495187571395589072561682/10^30 := by
  apply advance 11 step11.1 18446741360773484474 2712936067141 18446742717241468171 7074237578628960 <;> norm_num

theorem step13 : Range 13 ((18446743734592527637:ℕ)/2^64) (999999981616429293808346915400/10^30) (999999981616429293808346915405/10^30) ∧
    (primitive 13).im = (3537118854339415:ℕ)/2^64 ∧
    191747597310703307439809561/10^30 ≤ Real.sin (angle 13) ∧ Real.sin (angle 13) ≤ 191747597310703307440009562/10^30 := by
  apply advance 12 step12.1 18446743395475509893 678234041722 18446743734592527637 3537118854339415 <;> norm_num

theorem step14 : Range 14 ((18446743988930295426:ℕ)/2^64) (999999995404107312890971933137/10^30) (999999995404107312890971933142/10^30) ∧
    (primitive 14).im = (1768559435297580:ℕ)/2^64 ∧
    95873799095977345870417210/10^30 ≤ Real.sin (angle 14) ∧ Real.sin (angle 14) ≤ 95873799095977345870617211/10^30 := by
  apply advance 13 step13.1 18446743904151039626 169558511989 18446743988930295426 1768559435297580 <;> norm_num


theorem primitive3 : ‖primitive 3 - exactRoot 3‖ ≤ 2/10^19 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  obtain ⟨⟨hr,l,h⟩,hi,u,v⟩ := step3
  simp only [Complex.sub_re, Complex.sub_im, hr, hi, exactRoot]
  push_cast
  rw [abs_eq_max_neg, abs_eq_max_neg, max_def, max_def]
  split_ifs <;> linarith

theorem primitive14 : ‖primitive 14 - exactRoot 14‖ ≤ 9/10^18 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  obtain ⟨⟨hr,l,h⟩,hi,u,v⟩ := step14
  simp only [Complex.sub_re, Complex.sub_im, hr, hi, exactRoot]
  push_cast
  rw [abs_eq_max_neg, abs_eq_max_neg, max_def, max_def]
  split_ifs <;> linarith

end
end AdvancedEncryption.ExpLUT.Practical.Source
