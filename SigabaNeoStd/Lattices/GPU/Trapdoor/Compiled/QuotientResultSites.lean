import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientResult
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientRoundSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientExitSites

/-!
# Quotient result in the white sampler
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Result
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Scalar.Depot (Holds region numWord denWord quoWord)

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-! ## Code certificates -/

theorem white_code : Code Gate.white white_kernel.body :=
  ⟨Round.white_code,Exit.white_code,by decide⟩

variable {lanes gx gy gz : ℕ} {args : List ℕ} {heap : List Alloc} {R : Loc → Prop} {M : Mem}
  {s a z : Thread} {x d q v e bucket : ℕ} {X : ℕ → ℕ}

/-! ## The input of the cutoff call -/

theorem white_input (h : Out Gate.white s z q X) (hb : s.regs 256 = some bucket) :
    Cutoff.whiteCall.Input z q bucket :=
  h.input rfl (fun i hi => by interval_cases i <;> rfl) rfl (by decide) hb

/-! ## White -/

/-- The quotient of white after its entry, from the remainder shift at 573
or the saturated exit at 691 to the cutoff call at 724. The state `s` is the
one before the entry. The frame is `__local_depot1` at 786432. -/
theorem white_run {u : Lanes lanes gx gy gz}
    (hc : (((shape lanes gx gy gz args heap).prog white_kernel).env u).code = white_kernel.body)
    (hd : d < 2^249) (done : Gate.Done Gate.white s a x d)
    (num : s.regs 346 = some 786432) (den : s.regs 347 = some 786464)
    (quo : s.regs 348 = some 786496)
    (bytes : ∀ n < 3, ∀ j < 8, s.regs (221+(8*n+j)) = some (bits (X n) (8*j) 8))
    (hX : ∀ n < 3, X n < 2^64) (hb : s.regs 256 = some bucket)
    (denominator : Holds Scalar.Depot.white u denWord 8 (64*d) M)
    (quotient : Holds Scalar.Depot.white u quoWord 8 0 M)
    (hR : ∀ l, region Scalar.Depot.white u numWord 8 l ∨
      region Scalar.Depot.white u denWord 8 l ∨ region Scalar.Depot.white u quoWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog white_kernel) u R M
        (after Scalar.Depot.white u x d M) a z (written Scalar.Depot.white u x d) ∧
      Cutoff.whiteCall.Input z (Fixed.quotient x d) bucket ∧
      (∀ n < 3, z.regs (647+n) = some (X n)) ∧ (∀ r < 353, z.regs r = s.regs r) ∧
      Out Gate.white s z (Fixed.quotient x d) X := by
  obtain ⟨z,path,out⟩ := run (args := args) (heap := heap) white_code Scalar.Depot.white_in hc
    hd done num den quo bytes hX denominator quotient hR
  exact ⟨z,path,white_input out hb,out.coins,fun _ hr => out.low hr,out⟩

/-- The whole quotient of white, from 404 to the cutoff call at 724. -/
theorem white_divide {u : Lanes lanes gx gy gz}
    (hc : (((shape lanes gx gy gz args heap).prog white_kernel).env u).code = white_kernel.body)
    (safe : s.fault = false) (line : s.pc = 404)
    (num : s.regs 346 = some 786432) (den : s.regs 347 = some 786464)
    (quo : s.regs 348 = some 786496) (hx : x < 2^256) (hd : d < 2^249)
    (words : ∀ i < 8, i ≠ 3 → s.regs (Gate.white.shift.word i) = some (Fixed.word x i))
    (wide : s.regs 402 = some v) (third : v % 2^32 = Fixed.word x 3)
    (dens : ∀ i < 7, s.regs (Gate.white.norm.word i) = some (Fixed.word d i))
    (top : s.regs 345 = some e) (high : e % 2^32 = Fixed.word d 7)
    (bytes : ∀ n < 3, ∀ j < 8, s.regs (221+(8*n+j)) = some (bits (X n) (8*j) 8))
    (hX : ∀ n < 3, X n < 2^64) (hb : s.regs 256 = some bucket)
    (numerator : Holds Scalar.Depot.white u numWord 8 x M)
    (hR : ∀ l, region Scalar.Depot.white u numWord 8 l ∨
      region Scalar.Depot.white u denWord 8 l ∨ region Scalar.Depot.white u quoWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog white_kernel) u R M
        (final Scalar.Depot.white u x d M) s z (touched Scalar.Depot.white u x d) ∧
      Cutoff.whiteCall.Input z (Fixed.quotient x d) bucket ∧
      (∀ n < 3, z.regs (647+n) = some (X n)) ∧ (∀ r < 353, z.regs r = s.regs r) ∧
      Out Gate.white s z (Fixed.quotient x d) X := by
  obtain ⟨z,path,out⟩ := divide (args := args) (heap := heap) Gate.white_code white_code
    Scalar.Depot.white_in hc safe line num den quo hx hd words wide third dens top high bytes hX
    numerator hR
  exact ⟨z,path,white_input out hb,out.coins,fun _ hr => out.low hr,out⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Result
