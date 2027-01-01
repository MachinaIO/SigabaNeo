import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarNumerator
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarArithmeticSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientGateSites

/-!
# Numerator stores and quotient entry in the white sampler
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

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Numerator
