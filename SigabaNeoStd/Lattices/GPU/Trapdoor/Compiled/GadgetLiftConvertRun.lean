import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftConvertPositive
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEntryLoad

/-!
# Instructions 37 to 133 of gadget_kernel

A lane that arrives at instruction 37 with a word `v` below `2^31` in register 36 reaches
instruction 134 without a store. Register 37 then holds `v` and register 114 holds the
binary64 word `word v`, which reads the magnitude `v` with a negative sign, or zero. The
kernel emits the general conversion of a signed 128-bit integer, and the run follows the
two paths that a word of this size takes. Registers outside 37 to 114 are untouched, and
the carry register 40 is not reported.

`convert` holds for every instruction list that carries the segment. `lift` instantiates
it for a lane of the compiled gadget_kernel that enters with the reduced difference of
its target word and its `ap` word.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftConvert
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor.Double
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {v : ℕ}

/-- Registers on arrival at instruction 134: the binary64 word of `-v` in register 114
and the widened word in register 37, above the kept registers. -/
def converted (v : ℕ) (ρ : SymRegs) : SymRegs := (114,u (word v))::(37,u v)::ρ

/-- Instructions 37 to 133 on any word below `2^31`. -/
theorem convert (hc : (P.env t).code = C) (K : ConvertCode C) (hw : (P.env t).window = 0)
    (hρ : ∀ a ∈ ρ, a.1 < 37 ∨ 114 < a.1) (h36 : look ρ 36 = some (u v)) (hl : v < 2^31)
    (hs : Abs s 37 ρ) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 134 (converted v ρ) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · exact zero hc K hw hρ h36 hs
  · exact positive hc K hw hρ h36 hv hl hs

/-- A word below the modulus is below `2^31`. -/
theorem modulus_small (h : v < modulus) : v < 2^31 := by
  unfold modulus at h
  omega

/-- The word of register 114 reads the magnitude `v`, negative unless `v` is zero. -/
theorem converted_spec (h : v < modulus) : Represents (decide (0 < v)) (word v) v :=
  word_spec (modulus_small h)

/-- The registers of an accepted lane lie below register 37. -/
theorem accepted_low {p : Params} (t : Id p) (x a : ℕ) :
    ∀ r ∈ accepted t x a, r.1 < 37 := by
  intro r hr
  simp only [accepted,entered,frame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl <;> exact Nat.lt_of_sub_eq_succ rfl

/-- Instructions 37 to 133 of the compiled gadget_kernel: an accepted lane with the
target word `x` and the `ap` word `a` below the modulus reaches instruction 134 with the
binary64 word of the negated reduced difference in register 114. -/
theorem lift {p : Params} {R : WriteSet} {N : Mem} {x a : ℕ} {t : Id p} {s : Thread}
    (hx : x < modulus) (ha : a < modulus) (hs : Abs s 37 (accepted t x a)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 134 (converted (Entry.gap x a) (accepted t x a)) :=
  convert (Entry.code t) convert_code (Entry.window t)
    (fun r hr => .inl (accepted_low t x a r hr)) rfl
    (modulus_small (Entry.gap_lt hx ha)) hs

/-- The word that `lift` leaves in register 114 reads the reduced difference. -/
theorem lift_spec {x a : ℕ} (hx : x < modulus) (ha : a < modulus) :
    Represents (decide (0 < Entry.gap x a)) (word (Entry.gap x a)) (Entry.gap x a) :=
  converted_spec (Entry.gap_lt hx ha)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftConvert
