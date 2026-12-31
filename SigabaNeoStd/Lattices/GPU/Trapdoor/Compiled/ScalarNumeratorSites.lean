import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarNumerator
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarArithmeticSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientGateSites

/-!
# The numerator stores and the quotient entry in white and gadget

Each certificate compares the eight decoded stores of a site with the
shared listing of `ScalarNumerator.lean` and joins the certificate of the
entry of the quotient. The sites are those of `ScalarArithmeticSites.lean`
and of `QuotientGateSites.lean`, and each block is stated in the local frame
of the scalar sampler it belongs to.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Numerator
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Scalar.Depot (region numWord denWord)

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 396 to 572 of `white_kernel`. The stores are PCs 396 to 403. -/
def white : Site := ⟨Arithmetic.white,Lex.whiteStart⟩

theorem white_gate : white.gate = Quotient.Gate.white := rfl

theorem white_code : Code white white_kernel.body := ⟨rfl,Quotient.Gate.white_code⟩

/-- PCs 660 to 836 of `gadget_kernel`. The stores are PCs 660 to 667. -/
def gadgetA : Site := ⟨Arithmetic.gadgetA,Lex.gadgetStartA⟩

theorem gadgetA_gate : gadgetA.gate = Quotient.Gate.gadgetA := rfl

theorem gadgetA_code : Code gadgetA gadget_kernel.body := ⟨rfl,Quotient.Gate.gadgetA_code⟩

/-- PCs 3123 to 3299 of `gadget_kernel`. The stores are PCs 3123 to 3130. -/
def gadgetB : Site := ⟨Arithmetic.gadgetB,Lex.gadgetStartB⟩

theorem gadgetB_gate : gadgetB.gate = Quotient.Gate.gadgetB := rfl

theorem gadgetB_code : Code gadgetB gadget_kernel.body := ⟨rfl,Quotient.Gate.gadgetB_code⟩

/-! ## Layouts -/

/-- The positions and the registers of a site: the first store, the entry
of the quotient, the remainder shift and the saturated exit, then the
address register of the numerator, the eight registers that the stores
read, the bound below which every register keeps its value, and the first
of the twenty-four coin bytes. -/
def layout (c : Site) : List ℕ × ℕ × List ℕ × ℕ × ℕ :=
  ([c.pc,c.gate.pc,c.ready,c.full],c.arith.ptr 0,(List.range 8).map c.arith.num,c.low,
    Quotient.Exit.byte c.gate.shift 0)

theorem white_layout : layout white =
    ([396,404,573,691],346,[353,368,386,403,408,413,418,420],421,221) := rfl

theorem gadgetA_layout : layout gadgetA =
    ([660,668,837,955],567,[574,589,607,624,629,634,639,641],642,442) := rfl

theorem gadgetB_layout : layout gadgetB =
    ([3123,3131,3300,3418],2777,[2784,2799,2817,2834,2839,2844,2849,2851],2852,2652) := rfl

/-! ## The blocks -/

variable {lanes gx gy gz : ℕ} {args : List ℕ} {heap : List Alloc} {R : Loc → Prop} {M : Mem}
  {s₀ s : Thread} {x d : ℕ}

/-- The block of white, from the first store at 396 to the remainder shift
at 573 or to the saturated exit at 691. The frame is `__local_depot1` at
786432. -/
theorem white_run {u : Lanes lanes gx gy gz}
    (hc : (((shape lanes gx gy gz args heap).prog white_kernel).env u).code = white_kernel.body)
    (start : Arithmetic.Exit Arithmetic.white s₀ s 786432 x d)
    (hx : x < 2^256) (hd : d < 2^249)
    (hR : ∀ l, region Depot.white u numWord 8 l ∨ region Depot.white u denWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog white_kernel) u R M
        (after Depot.white u x d M) s z (written Depot.white u) ∧
      Quotient.Gate.Done Quotient.Gate.white s z x d ∧ z.fault = false ∧
      z.pc = (if x < 64*d then 573 else 691) ∧ ∀ r < 421, z.regs r = s.regs r := by
  obtain ⟨z,path,done⟩ := run_after (c := white) (M := M) white_code Depot.white_in hc start hx
    hd hR
  exact ⟨z,path,done,done_safe done,done_line done,done_frame done⟩

/-- The block of the first gadget site, from the first store at 660 to the
remainder shift at 837 or to the saturated exit at 955. The frame is
`__local_depot1` at 1572864. -/
theorem gadgetA_run {u : Lanes lanes gx gy gz}
    (hc : (((shape lanes gx gy gz args heap).prog gadget_kernel).env u).code =
      gadget_kernel.body)
    (start : Arithmetic.Exit Arithmetic.gadgetA s₀ s 1572864 x d)
    (hx : x < 2^256) (hd : d < 2^249)
    (hR : ∀ l, region Depot.gadgetA u numWord 8 l ∨
      region Depot.gadgetA u denWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog gadget_kernel) u R M
        (after Depot.gadgetA u x d M) s z (written Depot.gadgetA u) ∧
      Quotient.Gate.Done Quotient.Gate.gadgetA s z x d ∧ z.fault = false ∧
      z.pc = (if x < 64*d then 837 else 955) ∧ ∀ r < 642, z.regs r = s.regs r := by
  obtain ⟨z,path,done⟩ := run_after (c := gadgetA) (M := M) gadgetA_code Depot.gadgetA_in hc
    start hx hd hR
  exact ⟨z,path,done,done_safe done,done_line done,done_frame done⟩

/-- The block of the second gadget site, from the first store at 3123 to
the remainder shift at 3300 or to the saturated exit at 3418. The frame is
`__local_depot1@6` at 1835008. -/
theorem gadgetB_run {u : Lanes lanes gx gy gz}
    (hc : (((shape lanes gx gy gz args heap).prog gadget_kernel).env u).code =
      gadget_kernel.body)
    (start : Arithmetic.Exit Arithmetic.gadgetB s₀ s 1835008 x d)
    (hx : x < 2^256) (hd : d < 2^249)
    (hR : ∀ l, region Depot.gadgetB u numWord 8 l ∨
      region Depot.gadgetB u denWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog gadget_kernel) u R M
        (after Depot.gadgetB u x d M) s z (written Depot.gadgetB u) ∧
      Quotient.Gate.Done Quotient.Gate.gadgetB s z x d ∧ z.fault = false ∧
      z.pc = (if x < 64*d then 3300 else 3418) ∧ ∀ r < 2852, z.regs r = s.regs r := by
  obtain ⟨z,path,done⟩ := run_after (c := gadgetB) (M := M) gadgetB_code Depot.gadgetB_in hc
    start hx hd hR
  exact ⟨z,path,done,done_safe done,done_line done,done_frame done⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Numerator
