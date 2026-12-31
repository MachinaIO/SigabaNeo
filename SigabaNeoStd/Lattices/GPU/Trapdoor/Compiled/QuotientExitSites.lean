import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientExit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientShiftSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffCalls

/-!
# The three compiled quotient exits in white and gadget

Each certificate compares all forty-two decoded instructions of a site with the shared
program. White runs instructions 682 to 723, gadget 946 to 987 and 3409 to 3450. A site
loads at its first nine instructions, saturates at the next nine and packs the coins at the
last twenty-four. The block ends at the first instruction of a cutoff call, and its final
state is the input of that call.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Exit
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Shift (Site)

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-! ## Code certificates -/

theorem white_code : Code Shift.white white_kernel.body := rfl

theorem gadgetA_code : Code Shift.gadgetA gadget_kernel.body := rfl

theorem gadgetB_code : Code Shift.gadgetB gadget_kernel.body := rfl

/-- The positions, the pointer register, the word registers from word 0 up, the coin
registers and the first byte register of a site. -/
def layout (c : Site) : List ℕ × ℕ × List ℕ × List ℕ × ℕ :=
  ([normal c,saturated c,join c,stop c],ptr c,(List.range 8).map (word c),
    (List.range 3).map (coin c),byte c 0)

theorem white_layout : layout Shift.white =
    ([682,691,700,724],348,[646,645,644,643,642,641,640,639],[647,648,649],221) := rfl

theorem gadgetA_layout : layout Shift.gadgetA =
    ([946,955,964,988],569,[867,866,865,864,863,862,861,860],[868,869,870],442) := rfl

theorem gadgetB_layout : layout Shift.gadgetB =
    ([3409,3418,3427,3451],2779,[3077,3076,3075,3074,3073,3072,3071,3070],[3078,3079,3080],
      2652) := rfl

/-! ## The input of the cutoff call -/

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem} {s z : Thread}
  {W : WriteSet} {c : Site} {C : List PInstr} {q l bucket : ℕ} {x : ℕ → ℕ}

/-- The final state of an exit is the input of the cutoff call that starts at its last
position, reads the word registers and takes its bucket from a register the exit keeps. -/
theorem Output.input {f : Cutoff.Call} {b : ℕ} (h : Output c s z q x)
    (first : f.first = stop c) (src : ∀ i < 8, f.src i = word c i)
    (key : f.bucket = some b) (kept : Kept c b) (hb : s.regs b = some bucket) :
    f.Input z q bucket := by
  refine ⟨h.safe,h.line.trans first.symm,fun i hi => ?_,?_⟩
  · rw [src i hi]
    exact h.words i hi
  · rw [key]
    exact (h.frame b kept).trans hb

theorem white_input (h : Output Shift.white s z q x) (hb : s.regs 256 = some bucket) :
    Cutoff.whiteCall.Input z q bucket :=
  h.input rfl (fun i hi => by interval_cases i <;> rfl) rfl (.inl (by decide)) hb

theorem gadgetA_input (h : Output Shift.gadgetA s z q x) (hb : s.regs 477 = some bucket) :
    Cutoff.gadget0Call.Input z q bucket :=
  h.input rfl (fun i hi => by interval_cases i <;> rfl) rfl (.inl (by decide)) hb

theorem gadgetB_input (h : Output Shift.gadgetB s z q x) (hb : s.regs 2687 = some bucket) :
    Cutoff.gadget1Call.Input z q bucket :=
  h.input rfl (fun i hi => by interval_cases i <;> rfl) rfl (.inl (by decide)) hb

/-! ## White -/

/-- The normal exit of white, from 682 to the cutoff call at 724. -/
theorem white_normal (hc : (P.env t).code = white_kernel.body) (safe : s.fault = false)
    (line : s.pc = 682) (hp : s.regs 348 = some l) (room : l+32 ≤ 2^64)
    (mem : ∀ i < 8, Load (P.env t) R M (.sp .local) 4 (l+4*i) (Fixed.word q i))
    (bytes : ∀ k < 3, ∀ j < 8, s.regs (221+(8*k+j)) = some (bits (x k) (8*j) 8))
    (hx : ∀ k < 3, x k < 2^64) (hb : s.regs 256 = some bucket) :
    ∃ z, Lane P t R M N s z blank ∧ Cutoff.whiteCall.Input z q bucket ∧
      (∀ k < 3, z.regs (647+k) = some (x k)) ∧
      ∀ r, r < 639 ∨ 649 < r → z.regs r = s.regs r := by
  obtain ⟨z,path,out⟩ := run_normal (N := N) white_code hc safe line hp room mem bytes hx
  exact ⟨z,path,white_input out hb,out.coins,out.frame⟩

/-- The saturated exit of white, from 691 to the cutoff call at 724. -/
theorem white_saturated (hc : (P.env t).code = white_kernel.body) (safe : s.fault = false)
    (line : s.pc = 691) (hp : s.regs 348 = some l) (room : l+32 ≤ 2^64)
    (mem : Store (P.env t) N (.sp .local) 4 (l+28) 64 W)
    (bytes : ∀ k < 3, ∀ j < 8, s.regs (221+(8*k+j)) = some (bits (x k) (8*j) 8))
    (hx : ∀ k < 3, x k < 2^64) (hb : s.regs 256 = some bucket) :
    ∃ z, Lane P t R M N s z W ∧ Cutoff.whiteCall.Input z (2^230) bucket ∧
      (∀ k < 3, z.regs (647+k) = some (x k)) ∧
      ∀ r, r < 639 ∨ 649 < r → z.regs r = s.regs r := by
  obtain ⟨z,path,out⟩ := run_saturated (R := R) (M := M) white_code hc safe line hp room mem
    bytes hx
  exact ⟨z,path,white_input out hb,out.coins,out.frame⟩

/-! ## The first gadget site -/

/-- The normal exit of the first gadget site, from 946 to the cutoff call at 988. -/
theorem gadgetA_normal (hc : (P.env t).code = gadget_kernel.body) (safe : s.fault = false)
    (line : s.pc = 946) (hp : s.regs 569 = some l) (room : l+32 ≤ 2^64)
    (mem : ∀ i < 8, Load (P.env t) R M (.sp .local) 4 (l+4*i) (Fixed.word q i))
    (bytes : ∀ k < 3, ∀ j < 8, s.regs (442+(8*k+j)) = some (bits (x k) (8*j) 8))
    (hx : ∀ k < 3, x k < 2^64) (hb : s.regs 477 = some bucket) :
    ∃ z, Lane P t R M N s z blank ∧ Cutoff.gadget0Call.Input z q bucket ∧
      (∀ k < 3, z.regs (868+k) = some (x k)) ∧
      ∀ r, r < 860 ∨ 870 < r → z.regs r = s.regs r := by
  obtain ⟨z,path,out⟩ := run_normal (N := N) gadgetA_code hc safe line hp room mem bytes hx
  exact ⟨z,path,gadgetA_input out hb,out.coins,out.frame⟩

/-- The saturated exit of the first gadget site, from 955 to the cutoff call at 988. -/
theorem gadgetA_saturated (hc : (P.env t).code = gadget_kernel.body) (safe : s.fault = false)
    (line : s.pc = 955) (hp : s.regs 569 = some l) (room : l+32 ≤ 2^64)
    (mem : Store (P.env t) N (.sp .local) 4 (l+28) 64 W)
    (bytes : ∀ k < 3, ∀ j < 8, s.regs (442+(8*k+j)) = some (bits (x k) (8*j) 8))
    (hx : ∀ k < 3, x k < 2^64) (hb : s.regs 477 = some bucket) :
    ∃ z, Lane P t R M N s z W ∧ Cutoff.gadget0Call.Input z (2^230) bucket ∧
      (∀ k < 3, z.regs (868+k) = some (x k)) ∧
      ∀ r, r < 860 ∨ 870 < r → z.regs r = s.regs r := by
  obtain ⟨z,path,out⟩ := run_saturated (R := R) (M := M) gadgetA_code hc safe line hp room mem
    bytes hx
  exact ⟨z,path,gadgetA_input out hb,out.coins,out.frame⟩

/-! ## The second gadget site -/

/-- The normal exit of the second gadget site, from 3409 to the cutoff call at 3451. -/
theorem gadgetB_normal (hc : (P.env t).code = gadget_kernel.body) (safe : s.fault = false)
    (line : s.pc = 3409) (hp : s.regs 2779 = some l) (room : l+32 ≤ 2^64)
    (mem : ∀ i < 8, Load (P.env t) R M (.sp .local) 4 (l+4*i) (Fixed.word q i))
    (bytes : ∀ k < 3, ∀ j < 8, s.regs (2652+(8*k+j)) = some (bits (x k) (8*j) 8))
    (hx : ∀ k < 3, x k < 2^64) (hb : s.regs 2687 = some bucket) :
    ∃ z, Lane P t R M N s z blank ∧ Cutoff.gadget1Call.Input z q bucket ∧
      (∀ k < 3, z.regs (3078+k) = some (x k)) ∧
      ∀ r, r < 3070 ∨ 3080 < r → z.regs r = s.regs r := by
  obtain ⟨z,path,out⟩ := run_normal (N := N) gadgetB_code hc safe line hp room mem bytes hx
  exact ⟨z,path,gadgetB_input out hb,out.coins,out.frame⟩

/-- The saturated exit of the second gadget site, from 3418 to the cutoff call at 3451. -/
theorem gadgetB_saturated (hc : (P.env t).code = gadget_kernel.body) (safe : s.fault = false)
    (line : s.pc = 3418) (hp : s.regs 2779 = some l) (room : l+32 ≤ 2^64)
    (mem : Store (P.env t) N (.sp .local) 4 (l+28) 64 W)
    (bytes : ∀ k < 3, ∀ j < 8, s.regs (2652+(8*k+j)) = some (bits (x k) (8*j) 8))
    (hx : ∀ k < 3, x k < 2^64) (hb : s.regs 2687 = some bucket) :
    ∃ z, Lane P t R M N s z W ∧ Cutoff.gadget1Call.Input z (2^230) bucket ∧
      (∀ k < 3, z.regs (3078+k) = some (x k)) ∧
      ∀ r, r < 3070 ∨ 3080 < r → z.regs r = s.regs r := by
  obtain ⟨z,path,out⟩ := run_saturated (R := R) (M := M) gadgetB_code hc safe line hp room mem
    bytes hx
  exact ⟨z,path,gadgetB_input out hb,out.coins,out.frame⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Exit
