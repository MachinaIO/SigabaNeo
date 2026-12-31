import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientGate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientInitSites

/-!
# The quotient entries in white and gadget

Each site joins the certified sites of its remainder shift, its
normalisation and its comparison. The certificate adds that the blocks are
adjacent and that they use the same registers. The entries are stated in the
local frame of the scalar sampler they belong to.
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

/-- PCs 668 to 836 of `gadget_kernel`. -/
def gadgetA : Site := ⟨Shift.gadgetA,Normalize.gadgetA,Lex.gadgetStartA⟩

theorem gadgetA_code : Code gadgetA gadget_kernel.body :=
  ⟨Init.gadgetA_code,Normalize.gadgetA_code,Lex.gadgetStartA_code,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl⟩

/-- PCs 3131 to 3299 of `gadget_kernel`. -/
def gadgetB : Site := ⟨Shift.gadgetB,Normalize.gadgetB,Lex.gadgetStartB⟩

theorem gadgetB_code : Code gadgetB gadget_kernel.body :=
  ⟨Init.gadgetB_code,Normalize.gadgetB_code,Lex.gadgetStartB_code,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl⟩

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

theorem gadgetA_layout : layout gadgetA =
    ([668,677,813,827,837,955],[567,568,569],[574,589,607,781,629,634,639,641],623,
      [492,509,529,548,554,560,565,566],[770,769,766,763,760,757,754,751],
      [782,783,784,785,786,787,788,789],[790,642,642],442) := rfl

theorem gadgetB_layout : layout gadgetB =
    ([3131,3140,3276,3290,3300,3418],[2777,2778,2779],
      [2784,2799,2817,2991,2839,2844,2849,2851],2833,
      [2702,2719,2739,2758,2764,2770,2775,2776],[2980,2979,2976,2973,2970,2967,2964,2961],
      [2992,2993,2994,2995,2996,2997,2998,2999],[3000,2852,2852],2652) := rfl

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

/-- The entry of the first gadget site, from 668 to the remainder shift at
837 or to the saturated exit at 955. The frame is `__local_depot1` at
1572864. -/
theorem gadgetA_run {u : Lanes lanes gx gy gz}
    (hc : (((shape lanes gx gy gz args heap).prog gadget_kernel).env u).code =
      gadget_kernel.body)
    (safe : s.fault = false) (line : s.pc = 668)
    (num : s.regs 567 = some 1572864) (den : s.regs 568 = some 1572896)
    (quo : s.regs 569 = some 1572928) (hx : x < 2^256) (hd : d < 2^249)
    (words : ∀ i < 8, i ≠ 3 → s.regs (gadgetA.shift.word i) = some (Fixed.word x i))
    (wide : s.regs 623 = some h) (third : h % 2^32 = Fixed.word x 3)
    (dens : ∀ i < 7, s.regs (gadgetA.norm.word i) = some (Fixed.word d i))
    (top : s.regs 566 = some e) (high : e % 2^32 = Fixed.word d 7)
    (numerator : Holds Scalar.Depot.gadgetA u numWord 8 x M)
    (denominator : Holds Scalar.Depot.gadgetA u denWord 8 (64*d) N)
    (quotient : Holds Scalar.Depot.gadgetA u quoWord 8 0 N)
    (hR : ∀ l, region Scalar.Depot.gadgetA u numWord 8 l ∨
      region Scalar.Depot.gadgetA u denWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog gadget_kernel) u R M N s z
        (written Scalar.Depot.gadgetA u) ∧
      Done gadgetA s z x d ∧ z.fault = false ∧ z.pc = (if x < 64*d then 837 else 955) ∧
      ∀ r < 642, z.regs r = s.regs r := by
  obtain ⟨z,path,done⟩ := run gadgetA_code Scalar.Depot.gadgetA_in hc safe line num den quo hx
    hd words wide third dens top high numerator denominator quotient hR
  refine ⟨z,path,done,?_⟩
  unfold Done at done
  split at done
  · rename_i lt
    rw [ite_eq_left lt]
    exact ⟨done.safe,done.line,done.frame⟩
  · rename_i ge
    rw [ite_eq_right ge]
    exact ⟨done.safe,done.line,done.frame⟩

/-- The entry of the second gadget site, from 3131 to the remainder shift at
3300 or to the saturated exit at 3418. The frame is `__local_depot1@6` at
1835008. -/
theorem gadgetB_run {u : Lanes lanes gx gy gz}
    (hc : (((shape lanes gx gy gz args heap).prog gadget_kernel).env u).code =
      gadget_kernel.body)
    (safe : s.fault = false) (line : s.pc = 3131)
    (num : s.regs 2777 = some 1835008) (den : s.regs 2778 = some 1835040)
    (quo : s.regs 2779 = some 1835072) (hx : x < 2^256) (hd : d < 2^249)
    (words : ∀ i < 8, i ≠ 3 → s.regs (gadgetB.shift.word i) = some (Fixed.word x i))
    (wide : s.regs 2833 = some h) (third : h % 2^32 = Fixed.word x 3)
    (dens : ∀ i < 7, s.regs (gadgetB.norm.word i) = some (Fixed.word d i))
    (top : s.regs 2776 = some e) (high : e % 2^32 = Fixed.word d 7)
    (numerator : Holds Scalar.Depot.gadgetB u numWord 8 x M)
    (denominator : Holds Scalar.Depot.gadgetB u denWord 8 (64*d) N)
    (quotient : Holds Scalar.Depot.gadgetB u quoWord 8 0 N)
    (hR : ∀ l, region Scalar.Depot.gadgetB u numWord 8 l ∨
      region Scalar.Depot.gadgetB u denWord 8 l → R l) :
    ∃ z, Lane ((shape lanes gx gy gz args heap).prog gadget_kernel) u R M N s z
        (written Scalar.Depot.gadgetB u) ∧
      Done gadgetB s z x d ∧ z.fault = false ∧ z.pc = (if x < 64*d then 3300 else 3418) ∧
      ∀ r < 2852, z.regs r = s.regs r := by
  obtain ⟨z,path,done⟩ := run gadgetB_code Scalar.Depot.gadgetB_in hc safe line num den quo hx
    hd words wide third dens top high numerator denominator quotient hR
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
