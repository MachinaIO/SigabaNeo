import PE.ExpLUT.Practical.Reliability.CalendarSlots

/-! Signed host anchor cutoff, with both equality endpoints admitted and no modular alias. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open PackedRing
set_option maxRecDepth 3200

def within (m n : ℕ) (x : Fin m → Fin n → ℤ) :=
  decide (∀ j i, -2610114297 ≤ x j i ∧ x j i ≤ 2610114297)

theorem within_eq {m n : ℕ} (x : Fin m → Fin n → ℤ) :
    within m n x = true ↔ ∀ j i, -2610114297 ≤ x j i ∧ x j i ≤ 2610114297 :=
  decide_eq_true_iff

def cutoff (x : AnchorInt) := within calendar.mB calendar.n (signedRow x)

theorem signed_bound {x : AnchorInt} (hx : ∀ i, |x i| < 2^63)
    (j : Fin calendar.mB) (i : Fin calendar.n) :
    |signedRow x j i| < 2^63 := by
  refine Fin.addCases (motive := fun j : Fin (calendar.mBar+calendar.tau) =>
    |signedRow x j i| < 2^63) ?_ ?_ j
  · intro r
    simp only [signedRow,Fin.addCases_left]
    exact hx (.inl r,i)
  · intro r
    simp only [signedRow,Fin.addCases_right]
    exact hx (.inr r,i)

theorem centered {x : AnchorInt} (hx : ∀ i, |x i| < 2^63)
    (j : Fin calendar.mB) (i : Fin calendar.n) :
    (combine (encodeAnchor x) j i).valMinAbs = signedRow x j i := by
  let _ : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨signedRow_eq _ _ _,?_⟩
  have h := abs_lt.mp (signed_bound hx j i)
  have hq : (2:ℤ)^64 < calendar.q := by decide +kernel
  rw [Set.mem_Ioc]
  omega

theorem cutoff_iff {x : AnchorInt} (hx : ∀ i, |x i| < 2^63) :
    cutoff x = true ↔ Extension.boundedColumn (encodeAnchor x) := by
  rw [cutoff,within_eq]
  change (∀ (j : Fin calendar.mB) (i : Fin calendar.n),
    -2610114297 ≤ signedRow x j i ∧ signedRow x j i ≤ 2610114297) ↔
    ∀ j i, (combine (encodeAnchor x) j i).valMinAbs.natAbs ≤ 2610114297
  refine forall_congr' fun j => forall_congr' fun i => ?_
  rw [centered hx]
  omega

#print axioms cutoff_iff
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
