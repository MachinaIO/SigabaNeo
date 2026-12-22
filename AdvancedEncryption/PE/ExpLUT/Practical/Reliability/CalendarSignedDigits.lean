import PE.ExpLUT.Practical.Reliability.CalendarSigned

/-! The two published GPV digits are the signed integer inputs of the short transform. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Signed
open PackedRing
set_option maxRecDepth 2400
variable (l : List Packet) (v : Compact.R calendar) (j : ℕ)

def digits (u : Twin.Lane → Twin.Z) : Family := fun a k =>
  let e := (layout calendarProfile.ok).symm a
  Twin.digit v (e.1,k) (u (e.1,k)) e.2

theorem exact_digits (hl : j+calendar.n*calendar.tau*384 ≤ l.length)
    {u : Twin.Lane → Twin.Z} (h : Twin.rows l v j = some u) :
    digits v u = liftedDigits v (Twin.realize u) := by
  rw [Twin.rows_eq] at h
  funext a k
  let e := (layout calendarProfile.ok).symm a
  let i : Twin.Lane := (e.1,k)
  have hq : Twin.both l v j i = some (u i) := by
    rw [← Twin.run]
    exact GeneratedKey.gather_at _ h i
  change Twin.digit v i (u i) e.2 = finishDigit v (Twin.realize u) i.1 e.2 i.2
  rw [Twin.digit]
  split
  · rename_i he
    have hz : e.2 = (Twin.lo i).2.2 := Fin.ext he
    exact (Twin.final l v j i hl hq).2.2.2.2.1.trans
      ((Twin.local_state v u i (Twin.lo i).2.2).trans (congrArg (fun t =>
        finishDigit v (Twin.realize u) i.1 t i.2) hz.symm))
  · rename_i he
    simp only [finishDigit,he,ite_false,add_zero,Twin.realize]

theorem finite (hl : j+calendar.n*calendar.tau*384 ≤ l.length)
    {u : Twin.Lane → Twin.Z} (h : Twin.rows l v j = some u) :
    (FiniteSampler.steps actual v (GPV.schedule calendar) ⟨0,0⟩).read
      (Window.bits l j (calendar.n*calendar.tau)) = some (Twin.realize u) := by
  have hd := Job.complete l v j hl
  rw [Twin.rows_eq] at h
  rw [← Twin.steps_eq,h,Option.map_some] at hd
  rw [show actual = Job.tabs from rfl]
  exact hd.symm

theorem limit (hl : j+calendar.n*calendar.tau*384 ≤ l.length)
    {u : Twin.Lane → Twin.Z} (h : Twin.rows l v j = some u) :
    Bounded (digits v u) 1000000 := by
  rw [exact_digits l v j hl h]
  exact lifted_range (tape_reached (finite l v j hl h))

/-- Addition in the lower block and a two-prime signed convolution
in the upper block. The auxiliary CRT modulus is fixed across rows. -/
def lift (T : Trap calendar) (x : AnchorInt) (g : Family) : AnchorInt :=
  fun i => x i + match i.1 with
    | .inl r => signedConvolution (trapInt T r) g i.2
    | .inr d => g d i.2

theorem lift_eq (T : Trap calendar) (x : AnchorInt)
    (hl : j+calendar.n*calendar.tau*384 ≤ l.length)
    {u : Twin.Lane → Twin.Z} (h : Twin.rows l v j = some u) :
    lift T x (digits v u) = complete T x v (Twin.realize u) := by
  rw [exact_digits l v j hl h]
  rfl

#print axioms finite
#print axioms limit
#print axioms lift_eq
end Signed

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
