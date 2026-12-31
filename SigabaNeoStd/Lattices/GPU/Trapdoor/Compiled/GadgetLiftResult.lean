import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetUpdateSubtract
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFrames
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetColumnBounds
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReciprocalModel

/-!
# The start of the digit loop after a successful lift in gadget_kernel

`GadgetStream::sample` in `cuda/gaussian.cuh` draws a multiple `j` of the modulus around the
lift centre of a residue `v` and continues with the two-word value `v + 2013265921 * j`.
Instructions 2494 to 2509 of gadget_kernel form that value from the word of `j` in register
360 and the residue in register 37: a signed two-word product, then a carry chain through
128-bit registers. They also load the norm of the top digit position, the top power of the
base and the number of the top digit.

The lane arrives at instruction 2510 with the two words of `Radix.liftTarget v j` in registers
2248 and 2252, `normAt 2 30` in register 2256, `2^30` in register 2257 and `30` in register
2258. The block writes register 40 and registers 2246 to 2258 only.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftResult
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.Trapdoor.MP12 (Radix)
open SigabaNeo.Lattices.GPU.Trapdoor.Geometric (normAt)
open LiftFix (word Yields lo hi)
open Distance (Trace product_low product_high)
open Distance.Trace (fits reads push enter more leave block)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem} {s : Thread}

/-- The block writes register 40 and registers 2246 to 2258. -/
def written (r : ℕ) : Bool := r == 40 || (decide (2246 ≤ r) && decide (r ≤ 2258))

/-- The signed product of instructions 2494 and 2495 followed by the carry chain of
instructions 2496 to 2506: the two words of the lift target. -/
theorem target_words (v : ZMod 2013265921) {j : ℤ} (hj : -2^63 ≤ j ∧ j < 2^63) :
    LiftFix.narrow.apply [(AluOp.add 128).apply [LiftFix.widen.apply [(AluOp.mulLo 64).apply
      [lo j,2013265921]],LiftFix.widen.apply [v.val]]] = lo (Radix.liftTarget v j) ∧
    LiftFix.narrow.apply [(AluOp.add 128).apply [LiftFix.widen.apply [(AluOp.mulHi 64 true).apply
      [lo j,2013265921]],(AluOp.add 128).apply [LiftFix.widen.apply [0],
        (AluOp.setp .ge 128 false).apply [(AluOp.add 128).apply [LiftFix.widen.apply
          [(AluOp.mulLo 64).apply [lo j,2013265921]],LiftFix.widen.apply [v.val]],
          18446744073709551616]]]] = hi (Radix.liftTarget v j) := by
  have small : v.val < 2^64 := lt_trans v.val_lt (by decide)
  have e : Radix.liftTarget v j = j * (2013265921:ℕ) + v.val := by
    unfold Radix.liftTarget
    ring
  rw [product_low hj,product_high hj (by decide),e]
  exact Update.add_word _ small

/-- The registers at instruction 2510. -/
def result (v : ZMod 2013265921) (j : ℤ) : LiftFix.Words :=
  [(2248,lo (Radix.liftTarget v j)),(2252,hi (Radix.liftTarget v j)),(2256,normAt 2 30),
   (2257,2^30),(2258,30)]

theorem fits_result (v : ZMod 2013265921) (j : ℤ) : fits (result v j) := by
  refine ⟨?_,?_,?_,by decide,by decide,trivial⟩
  · unfold lo ofInt
    omega
  · unfold hi ofInt
    omega
  · rw [Reciprocal.liftNorm_eq]
    exact Reciprocal.liftNorm_pos.2

/-- Instructions 2494 to 2509 on natural-number registers. -/
theorem yields (v : ZMod 2013265921) {j : ℤ} (hj : -2^63 ≤ j ∧ j < 2^63) :
    Yields (block 2494 16) [(360,lo j),(37,v.val)] (result v j) :=
  ⟨_,rfl,congrArg some (target_words v hj).1,congrArg some (target_words v hj).2,
    congrArg some Reciprocal.liftNorm_eq.symm,rfl,rfl,trivial⟩

/-- Instructions 2494 to 2509 after a lift draw `j` of magnitude at most 129: the lane
arrives at instruction 2510 with the two words of the lift target in registers 2248 and
2252, the norm of the top digit position in register 2256, the top power of the base in
register 2257 and the top digit number in register 2258. Registers other than 40 and 2246
to 2258 are kept. -/
theorem run {ρ : SymRegs} {v : ZMod 2013265921} {j : ℤ}
    (hc : (P.env t).code = gadget_kernel.body)
    (hρ : ∀ e ∈ ρ, written e.1 = false)
    (h360 : look ρ 360 = some (u (lo j))) (h37 : look ρ 37 = some (u v.val))
    (hj : |j| ≤ 129) (hs : Abs s 2494 ρ) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 2510 ((2248,u (lo (Radix.liftTarget v j)))::
        (2252,u (hi (Radix.liftTarget v j)))::(2256,u (normAt 2 30))::(2257,u (2^30))::
        (2258,u 30)::ρ) := by
  obtain ⟨a,b⟩ := abs_le.mp hj
  have bj : -2^63 ≤ j ∧ j < 2^63 := by omega
  have start : Trace P t R M N written s 2494 [(360,lo j),(37,v.val)] :=
    enter written hs
      ⟨by unfold lo ofInt; omega,lt_trans v.val_lt (by decide),trivial⟩
      ⟨h360,h37,trivial⟩
  exact leave (more start hc 16 rfl (yields v bj)) (fits_result v j) hs hρ

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftResult
