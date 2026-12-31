import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDistanceSites

/-!
# Lanes through the two distance sites of gadget_kernel

A lane that enters the lift site at instruction 259 or the digit site at instruction 2713
with a candidate `z`, a centre floor `f` whose difference from the candidate is a 64-bit
integer, and a remainder below the denominator arrives after the site with the two words of
`Distance.distance (z - f) D rem` in its result registers. Every register that the site does
not write is kept.

Each site is stated three times: as a trace on natural-number registers, on the raw thread
registers, and against a list of 64-bit registers.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Distance
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open LiftFix (Words word Holds lo)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr}

/-! ## The lift site -/

section lift

variable {z f : ℤ} {rem : ℕ}

/-- Instructions 259 to 287 as a trace: the distance is in registers 242 and 243, and the
lane keeps every register other than 40 and 222 to 243. -/
theorem LiftCode.trace (K : LiftCode C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = 259)
    (cand : s.regs 210 = some (lo z)) (centre : s.regs 148 = some (lo f))
    (low : s.regs 150 = some rem) (high : s.regs 154 = some 0)
    (hx : -2^63 ≤ z - f ∧ z - f < 2^63) (hr : rem < 2013265921) :
    Trace P t R M N liftWritten s 288
      [(242,distance (z - f) 2013265921 rem % 2^64),
       (243,distance (z - f) 2013265921 rem / 2^64)] :=
  (Trace.start liftWritten (holds safe line (by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> assumption))).run hc liftSegment (window K) lift_length
    lift_targets (lift_yields hx hr)

/-- Instructions 259 to 287 on the thread registers. -/
theorem LiftCode.run (K : LiftCode C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = 259)
    (cand : s.regs 210 = some (lo z)) (centre : s.regs 148 = some (lo f))
    (low : s.regs 150 = some rem) (high : s.regs 154 = some 0)
    (hx : -2^63 ≤ z - f ∧ z - f < 2^63) (hr : rem < 2013265921) :
    ∃ e, Lane P t R M N s e blank ∧ e.fault = false ∧ e.pc = 288 ∧
      e.regs 242 = some (distance (z - f) 2013265921 rem % 2^64) ∧
      e.regs 243 = some (distance (z - f) 2013265921 rem / 2^64) ∧
      ∀ r, liftWritten r = false → e.regs r = s.regs r := by
  obtain ⟨e,lane,he,keep⟩ := K.trace (R := R) (M := M) (N := N) hc safe line cand centre low
    high hx hr
  exact ⟨e,lane,he.fault,he.pc,he.regs 242 _ rfl,he.regs 243 _ rfl,keep⟩

/-- Instructions 259 to 287 against a list of 64-bit registers that the site does not
write. -/
theorem LiftCode.abs {γ : SymRegs} (K : LiftCode C) (hc : (P.env t).code = C)
    (hγ : ∀ e ∈ γ, liftWritten e.1 = false) (hs : Abs s 259 γ)
    (cand : s.regs 210 = some (lo z)) (centre : s.regs 148 = some (lo f))
    (low : s.regs 150 = some rem) (high : s.regs 154 = some 0)
    (hx : -2^63 ≤ z - f ∧ z - f < 2^63) (hr : rem < 2013265921) :
    ∃ e, Lane P t R M N s e blank ∧
      Abs e 288 ((242,UInt64.ofNat (distance (z - f) 2013265921 rem % 2^64))::
        (243,UInt64.ofNat (distance (z - f) 2013265921 rem / 2^64))::γ) :=
  (K.trace hc hs.1 hs.2.1 cand centre low high hx hr).abs (distance_low_lt _ _ _)
    (lt_trans (distance_high_lt hx (by decide) hr) (by decide)) hγ hs

/-- The compiled gadget_kernel through its lift site. -/
theorem lift_run (hc : (P.env t).code = gadget_kernel.body)
    (safe : s.fault = false) (line : s.pc = 259)
    (cand : s.regs 210 = some (lo z)) (centre : s.regs 148 = some (lo f))
    (low : s.regs 150 = some rem) (high : s.regs 154 = some 0)
    (hx : -2^63 ≤ z - f ∧ z - f < 2^63) (hr : rem < 2013265921) :
    ∃ e, Lane P t R M N s e blank ∧ e.fault = false ∧ e.pc = 288 ∧
      e.regs 242 = some (distance (z - f) 2013265921 rem % 2^64) ∧
      e.regs 243 = some (distance (z - f) 2013265921 rem / 2^64) ∧
      ∀ r, liftWritten r = false → e.regs r = s.regs r :=
  lift_code.run hc safe line cand centre low high hx hr

end lift

/-! ## The digit site -/

section digit

variable {z f : ℤ} {D rem : ℕ}

/-- Instructions 2713 to 2744 as a trace: the distance is in registers 2450 and 2451, and
the lane keeps every register other than 40 and 2427 to 2451. -/
theorem DigitCode.trace (K : DigitCode C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = 2713)
    (cand : s.regs 2402 = some (lo z)) (centre : s.regs 2371 = some (lo f))
    (denom : s.regs 2256 = some D)
    (low : s.regs 2373 = some rem) (high : s.regs 2377 = some 0)
    (hx : -2^63 ≤ z - f ∧ z - f < 2^63) (hD : D < 2^63) (hr : rem < D) :
    Trace P t R M N digitWritten s 2745
      [(2450,distance (z - f) D rem % 2^64),(2451,distance (z - f) D rem / 2^64)] :=
  (Trace.start digitWritten (holds safe line (by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> assumption))).run hc digitSegment (window K)
    digit_length digit_targets (digit_yields hx hD hr)

/-- Instructions 2713 to 2744 on the thread registers. -/
theorem DigitCode.run (K : DigitCode C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = 2713)
    (cand : s.regs 2402 = some (lo z)) (centre : s.regs 2371 = some (lo f))
    (denom : s.regs 2256 = some D)
    (low : s.regs 2373 = some rem) (high : s.regs 2377 = some 0)
    (hx : -2^63 ≤ z - f ∧ z - f < 2^63) (hD : D < 2^63) (hr : rem < D) :
    ∃ e, Lane P t R M N s e blank ∧ e.fault = false ∧ e.pc = 2745 ∧
      e.regs 2450 = some (distance (z - f) D rem % 2^64) ∧
      e.regs 2451 = some (distance (z - f) D rem / 2^64) ∧
      ∀ r, digitWritten r = false → e.regs r = s.regs r := by
  obtain ⟨e,lane,he,keep⟩ := K.trace (R := R) (M := M) (N := N) hc safe line cand centre denom
    low high hx hD hr
  exact ⟨e,lane,he.fault,he.pc,he.regs 2450 _ rfl,he.regs 2451 _ rfl,keep⟩

/-- Instructions 2713 to 2744 against a list of 64-bit registers that the site does not
write. -/
theorem DigitCode.abs {γ : SymRegs} (K : DigitCode C) (hc : (P.env t).code = C)
    (hγ : ∀ e ∈ γ, digitWritten e.1 = false) (hs : Abs s 2713 γ)
    (cand : s.regs 2402 = some (lo z)) (centre : s.regs 2371 = some (lo f))
    (denom : s.regs 2256 = some D)
    (low : s.regs 2373 = some rem) (high : s.regs 2377 = some 0)
    (hx : -2^63 ≤ z - f ∧ z - f < 2^63) (hD : D < 2^63) (hr : rem < D) :
    ∃ e, Lane P t R M N s e blank ∧
      Abs e 2745 ((2450,UInt64.ofNat (distance (z - f) D rem % 2^64))::
        (2451,UInt64.ofNat (distance (z - f) D rem / 2^64))::γ) :=
  (K.trace hc hs.1 hs.2.1 cand centre denom low high hx hD hr).abs (distance_low_lt _ _ _)
    (lt_trans (distance_high_lt hx hD hr) (by decide)) hγ hs

/-- The compiled gadget_kernel through its digit site. -/
theorem digit_run (hc : (P.env t).code = gadget_kernel.body)
    (safe : s.fault = false) (line : s.pc = 2713)
    (cand : s.regs 2402 = some (lo z)) (centre : s.regs 2371 = some (lo f))
    (denom : s.regs 2256 = some D)
    (low : s.regs 2373 = some rem) (high : s.regs 2377 = some 0)
    (hx : -2^63 ≤ z - f ∧ z - f < 2^63) (hD : D < 2^63) (hr : rem < D) :
    ∃ e, Lane P t R M N s e blank ∧ e.fault = false ∧ e.pc = 2745 ∧
      e.regs 2450 = some (distance (z - f) D rem % 2^64) ∧
      e.regs 2451 = some (distance (z - f) D rem / 2^64) ∧
      ∀ r, digitWritten r = false → e.regs r = s.regs r :=
  digit_code.run hc safe line cand centre denom low high hx hD hr

end digit

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Distance
