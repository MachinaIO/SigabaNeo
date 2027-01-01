import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientGate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientInitSites

/-!
# Quotient entry in the white sampler
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Gate
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Scalar.Depot (Holds region numWord denWord quoWord)

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 404 to 572 of `white_kernel`. -/
def white : Site := ⟨Shift.white,Normalize.white,Lex.whiteStart⟩

theorem white_code : Code white white_kernel.body :=
  ⟨Init.white_code,Normalize.white_code,Lex.whiteStart_code,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## Layouts -/

/-- The positions and the registers of a site.

* The first instructions of the clearing block, the normalisation, the
  comparison, the entry block, the remainder shift and the saturated exit.
* The registers that address the numerator, the denominator and the quotient.
* The registers of the numerator words. Word three is read from the wide
  register and written to its own register by the entry block.
* The wide register of numerator word three.
* The registers of the denominator words on entry. Word seven is the low
  half of its register.
* The registers of the shifted denominator.
* The registers of its zero extension.
* The loop counter, the cleared register and the bound below which every
  register keeps its value.
* The first of the twenty-four coin bytes, which lie below that bound. -/
def layout (c : Site) :
    List ℕ × List ℕ × List ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ :=
  ([c.pc,c.norm.pc,c.lex.pc,Init.enter c.shift,c.ready,c.full],
    [c.num,c.den,c.quo],
    (List.range 8).map c.shift.word,Init.wide c.shift,(List.range 8).map c.norm.word,
    (List.range 8).map (Init.den c.shift),(List.range 8).map (Init.ext c.shift),
    [c.shift.count,Init.zero c.shift,c.low],Exit.byte c.shift 0)

theorem white_layout : layout white =
    ([404,413,549,563,573,691],[346,347,348],[353,368,386,560,408,413,418,420],402,
      [271,288,308,327,333,339,344,345],[549,548,545,542,539,536,533,530],
      [561,562,563,564,565,566,567,568],[569,421,421],221) := rfl

/-! ## The registers that the exits read -/

variable {c : Site} {s z : Thread} {x d h e j : ℕ}

/-- The exits address the quotient through the register that the entry reads. -/
theorem exit_ptr (c : Site) : Exit.ptr c.shift = c.quo := rfl

/-- The entry keeps the twenty-four coin bytes that the exits pack. -/
theorem byte_low (c : Site) (hj : j < 24) : Exit.byte c.shift j < c.low := by
  unfold Exit.byte Site.low
  omega

theorem Ready.byte (r : Ready c s z x d) (hj : j < 24) :
    z.regs (Exit.byte c.shift j) = s.regs (Exit.byte c.shift j) := r.frame _ (byte_low c hj)

theorem Full.byte (r : Full c s z d) (hj : j < 24) :
    z.regs (Exit.byte c.shift j) = s.regs (Exit.byte c.shift j) := r.frame _ (byte_low c hj)

/-- The saturated entry keeps the address of the quotient. -/
theorem Full.ptr (r : Full c s z d) : z.regs (Exit.ptr c.shift) = s.regs c.quo :=
  r.frame _ (by unfold Exit.ptr Site.low; omega)

/-! ## The entries -/

variable {lanes gx gy gz : ℕ} {args : List ℕ} {heap : List Alloc} {R : Loc → Prop} {M N : Mem}

/-- The entry of white, from 404 to the remainder shift at 573 or to the
saturated exit at 691. The frame is `__local_depot1` at 786432. -/
theorem white_run {u : Lanes lanes gx gy gz}
    (hc : (((shape lanes gx gy gz args heap).prog white_kernel).env u).code = white_kernel.body)
    (safe : s.fault = false) (line : s.pc = 404)
    (num : s.regs 346 = some 786432) (den : s.regs 347 = some 786464)
    (quo : s.regs 348 = some 786496) (hx : x < 2^256) (hd : d < 2^249)
    (words : ∀ i < 8, i ≠ 3 → s.regs (white.shift.word i) = some (Fixed.word x i))
    (wide : s.regs 402 = some h) (third : h % 2^32 = Fixed.word x 3)
    (dens : ∀ i < 7, s.regs (white.norm.word i) = some (Fixed.word d i))
    (top : s.regs 345 = some e) (high : e % 2^32 = Fixed.word d 7)
    (numerator : Holds Scalar.Depot.white u numWord 8 x M)
    (denominator : Holds Scalar.Depot.white u denWord 8 (64*d) N)
    (quotient : Holds Scalar.Depot.white u quoWord 8 0 N)
    (hR : ∀ l, region Scalar.Depot.white u numWord 8 l ∨
      region Scalar.Depot.white u denWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog white_kernel) u R M N s z
        (written Scalar.Depot.white u) ∧
      Done white s z x d ∧ z.fault = false ∧ z.pc = (if x < 64*d then 573 else 691) ∧
      ∀ r < 421, z.regs r = s.regs r := by
  obtain ⟨z,path,done⟩ := run white_code Scalar.Depot.white_in hc safe line num den quo hx hd
    words wide third dens top high numerator denominator quotient hR
  refine ⟨z,path,done,?_⟩
  unfold Done at done
  split at done
  · rename_i lt
    rw [ite_eq_left lt]
    exact ⟨done.safe,done.line,done.frame⟩
  · rename_i ge
    rw [ite_eq_right ge]
    exact ⟨done.safe,done.line,done.frame⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Gate
