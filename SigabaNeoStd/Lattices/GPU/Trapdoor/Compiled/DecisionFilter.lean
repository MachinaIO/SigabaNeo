import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRequest
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionConvert

/-!
# Instructions 873 to 963 of decision_first_kernel

Instruction 873 loads the first word of the comparison coin through the pointer in
register 755. Instructions 874 and 875 keep its leading 26 bits in register 767.
The binary64 filter then leaves the outcome of `Double.PTX.quick` on the bounds
`x - 256` and `x + y + 256` in register 769. The endpoint words come from
`Double.PTX.endpoints`, whose readings are ordered and in the range of the filter,
so the statement has no hypothesis on them.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000
set_option exponentiation.threshold 2048

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {s : Thread} {N : Mem} {x y : ℕ} {acc : ℕ}

/-- The bounds whose endpoints instructions 864 to 872 convert. -/
def filterBounds (x y : ℕ) : Decision.Bounds := ⟨x-256,x+y+256⟩

/-- Registers on arrival at instruction 964: the filter outcome above the registers of
the addition. -/
def filterOut (x y : ℕ) (acc : ℕ) (a : Request) : SymRegs :=
  (769,u (FP.code (Double.PTX.quick (filterBounds x y) (highBits a.coin))))::
    added x y acc 1572864 1572896

/-- The two endpoint words read the two arguments of the filter exactly. -/
theorem filterPair (hx : x < 2^230) (hy : y < 2^230) :
    Double.PTX.Pair (convertLow x y,convertHigh x y)
      ((Decision.data (filterBounds x y)).lo,(Decision.data (filterBounds x y)).hi) := by
  have l : (x-256) / 2^192 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  have h : (x+y+256) / 2^192 + 1 < 2^64 := convertPrefix_lt (by omega)
  exact ⟨(Double.PTX.shrink (Double.PTX.fromWord_eq l).1 (Double.PTX.word_value l).1
      (k := 32) (by decide)).1,
    (Double.PTX.shrink (Double.PTX.fromWord_eq h).2 (Double.PTX.word_value h).2
      (k := 32) (by decide)).1⟩

/-- The readings of the two endpoints are ordered. -/
theorem filterOrder (x y : ℕ) :
    (Decision.data (filterBounds x y)).lo ≤ (Decision.data (filterBounds x y)).hi := by
  have m : Decision.value (x-256) ≤ Decision.value (x+y+256) := by
    unfold Decision.value
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : x-256 ≤ x+y+256))
      (by positivity)
  exact (Decision.lo_le _).trans (m.trans (Decision.le_hi _))

/-- The leading 26 bits of the first coin word, as instructions 874 and 875 leave them. -/
theorem filterPrefix (a : Request) :
    (AluOp.shr 64 false).apply [a.word 0,38] = (highBits a.coin).val ∧
      (AluOp.cvt 32 64 false).apply [(highBits a.coin).val] = (highBits a.coin).val := by
  have w := a.fits 0
  have b := (highBits a.coin).isLt
  constructor
  · rw [← a.prefix]
    simp [AluOp.apply,Nat.shiftRight_eq_div_pow]
    omega
  · simp [AluOp.apply]
    omega

/-- Every register at instruction 876, newest first. -/
def filterAll (x y : ℕ) (acc : ℕ) (a : Request) : SymRegs :=
  (767,u (highBits a.coin).val)::(766,u (highBits a.coin).val)::(765,u (a.word 0))::
    convertOut x y acc (u coins.addr)

/-- A lane on a prepared request runs instructions 873 to 963 without a store. It loads
the first coin word, and reaches 964 with the outcome of the quick test in register 769:
0 to reject, 1 to accept and 2 to request the exact comparison. -/
theorem filterRun (h : Prepared base w key draw work coins heap f a) (hx : x < 2^230)
    (hy : y < 2^230) (hs : Abs s 873 (convertOut x y acc (u coins.addr))) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero stable
      (start base w key draw work coins heap f) N s z blank ∧ Abs z 964 (filterOut x y acc a) := by
  let P := machine base w key draw work coins heap
  let m := start base w key draw work coins heap f
  have dev := layout base w key draw work coins heap
  have hc := dev.code threadZero
  have hw := dev.window threadZero
  obtain ⟨sh,cv⟩ := filterPrefix a
  have pb : (highBits a.coin).val < 2^64 := (highBits a.coin).isLt.trans (by decide)
  have coin : Load (P.env threadZero) stable m (.sp .global) 8 (u coins.addr).toNat
      (u (a.word 0)).toNat := by
    simpa [addPtr] using readCoin h (i := 0) (by decide) stable_field
  have r : Reach P threadZero stable m N s 873 _ := ⟨s,Lane.nil s,hs⟩
  replace r := r.next fun _ k => straight (P := P) (t := threadZero) (R := stable) (M := m)
    (N := N) k hc hw 1 [u (a.word 0)]
    ((765,u (a.word 0))::convertOut x y acc (u coins.addr)) rfl
    ⟨coin,by repeat (first | exact trivial | refine ⟨rfl,?_⟩)⟩
  replace r := r.next fun _ k => FP.step k hc hw (dst := 766) (ws := [a.word 0,38])
    (v := (highBits a.coin).val) rfl rfl ⟨a.fits 0,by decide,trivial⟩ rfl rfl sh pb
  replace r := r.next fun _ k => FP.step k hc hw (dst := 767) (ws := [(highBits a.coin).val])
    (v := (highBits a.coin).val) rfl rfl ⟨pb,trivial⟩ rfl rfl cv pb
  have live : Live (filterAll (coins := coins) x y acc a)
      (FP.inputs (convertLow x y) (convertHigh x y) (highBits a.coin).val
        (added x y acc 1572864 1572896)) :=
    (by live)
  have below : ∀ b ∈ added x y acc 1572864 1572896, b.1 < 758 := by
    intro b hb
    have bound : (added x y acc 1572864 1572896).all (fun p => p.1 < 758) := rfl
    exact of_decide_eq_true (List.all_eq_true.mp bound b hb)
  have sep := Double.endpoints_separated (filterBounds x y)
  exact r.next fun _ k => FP.run_of_pair hc hw (convertLow_lt hx) (convertHigh_lt hx hy)
    (highBits a.coin) below (filterPair hx hy) sep.1 sep.2 (filterOrder x y)
    (k.sub (Live.sub live))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
