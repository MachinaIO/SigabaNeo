import PE.ExpLUT.Practical.Reliability.CalendarShape

/-! Uniform integer-center bounds at both calendar GPV events along a partially evaluated schedule. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Shape
open IntegerTable GPV Compact

/-- Even a rejected earlier scalar never consumes a later GPV event. -/
def Ready (es : List (Event calendar)) (d : Draws calendar) : Prop :=
  Gadget.Canonical d ∧ (∀ i k, (d.t i k).natAbs ≤ 98) ∧
    ∀ e ∈ es, Gadget.read d e = 0

theorem first_ready : Ready (schedule calendar) ⟨0,0⟩ := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ => by change (0:ℤ).natAbs ≤ 98; decide, ?_⟩
  intro e _
  rw [Gadget.read]
  split <;> rfl

theorem tower_size (i : Tower calendar) :
    0 < calendar.qPrimes.get i ∧ calendar.qPrimes.get i < 2^24 := by
  have h : ∀ x ∈ calendar.qPrimes, 0 < x ∧ x < 2^24 := by decide +kernel
  exact h _ (List.get_mem _ _)

theorem residue (v : R calendar) (i : Tower calendar) (k : Fin calendar.n) :
    ((v k).val : ZMod (calendar.qPrimes.get i)).val < calendar.qPrimes.get i := by
  let : NeZero (calendar.qPrimes.get i) := ⟨(tower_size i).1.ne'⟩
  exact ZMod.val_lt _

theorem zero_size (v : R calendar) (e : Event calendar) (d : Draws calendar)
    (he : e.2.2.val = 0) :
    (GPV.center v 64 e d).natAbs ≤ unit := by
  obtain ⟨i,k,j⟩ := e
  change j.val = 0 at he
  simp only [GPV.center,he,↓reduceIte,Int.natAbs_tdiv,Int.natAbs_mul,Int.natAbs_neg,
    Int.natAbs_natCast]
  exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (residue v i k).le)

theorem lift_size (v : R calendar) {es : List (Event calendar)} {d : Draws calendar}
    (hd : Ready es d) (i : Tower calendar) (k : Fin calendar.n) :
    (liftValue v d i k).natAbs < 2^31 := by
  let q := calendar.qPrimes.get i
  have ht := Nat.mul_le_mul_left q (hd.2.1 i k)
  have hv := residue v i k
  have hq := (tower_size i).2
  unfold liftValue
  dsimp only
  refine (Int.natAbs_add_le _ _).trans_lt ?_
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  unfold q at ht
  omega

theorem residual_zero (i : Tower calendar) (k : Fin calendar.n) (j : Place calendar)
    {es : List (Event calendar)} {d : Draws calendar}
    (hd : Ready ((i,k,j)::es) d) (hj : j.val ≠ 0) :
    ∑ b : Place calendar, (calendar.betaG:ℤ)^b.val * d.a i b k = 0 := by
  have hj' : j.val < 2 := j.isLt
  have hz := hd.2.2 (i,k,j) (List.mem_cons_self ..)
  simp only [Gadget.read,hj,↓reduceIte] at hz
  apply Finset.sum_eq_zero
  intro b _
  have hb : b.val < 2 := b.isLt
  by_cases h : b.val = 0
  · rw [hd.1 i b k h,mul_zero]
  · rw [show b = j by apply Fin.ext; omega,hz,mul_zero]

theorem digit_size (v : R calendar) (e : Event calendar)
    {es : List (Event calendar)} {d : Draws calendar} (hd : Ready (e::es) d) :
    Lookup.Sized (digitParams calendarProfile factors v e d) := by
  have hw := calendarSigma e
  have hw' : gadgetSigma calendarProfile e / unit < 2^54 := by
    have ht := hw.2
    unfold unit at *
    omega
  refine ⟨?_,hw.1,hw'⟩
  change (GPV.center v 64 e d).natAbs < 2^60*unit
  by_cases h0 : e.2.2.val = 0
  · exact (zero_size v e d h0).trans_lt (by decide)
  obtain ⟨i,k,j⟩ := e
  change j.val ≠ 0 at h0
  have hj : j.val = 1 := by have : j.val < 2 := j.isLt; omega
  have ht := lift_size v hd i k
  have hs := residual_zero i k j hd h0
  simp only [GPV.center,Nat.one_ne_zero,↓reduceIte,hs,sub_zero,hj,pow_one, Int.natAbs_tdiv, Int.natAbs_mul,
    Int.natAbs_natCast]
  refine (Nat.div_le_self _ _).trans_lt ?_
  change (liftValue v d i k).natAbs * 4096 * 18446744073709551616 < 2^60*unit
  unfold unit
  omega

theorem ready_write {e : Event calendar} {es : List (Event calendar)} {d : Draws calendar}
    (hd : Ready (e::es) d) (hf : e ∉ es)
    {z : ℤ} (hz : e.2.2.val = 0 → z.natAbs ≤ 98) : Ready es (GPV.write e d z) := by
  refine ⟨Gadget.write_canonical _ _ hd.1 _,?_,?_⟩
  · intro l k
    obtain ⟨i,a,j⟩ := e
    change j.val = 0 → z.natAbs ≤ 98 at hz
    by_cases he : j.val = 0
    · by_cases hi : l = i
      · subst l
        by_cases hk : k = a
        · subst k; simpa [GPV.write,he] using hz he
        · simpa [GPV.write,he,hk] using hd.2.1 i k
      · simpa [GPV.write,he,hi] using hd.2.1 l k
    · simpa [GPV.write,he] using hd.2.1 l k
  · intro b hb
    have hbe : b ≠ e := by rintro rfl; exact hf hb
    rw [Gadget.read_write,Function.update_of_ne hbe]
    exact hd.2.2 _ (List.mem_cons_of_mem _ hb)

#print axioms digit_size
#print axioms ready_write
end Shape

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
