import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientExit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientShiftSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffCalls

/-!
# Quotient exits in the white sampler
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Exit
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Shift (Site)

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-! ## Code certificates -/

theorem white_code : Code Shift.white white_kernel.body := rfl

/-- The positions, the pointer register, the word registers from word 0 up, the coin
registers and the first byte register of a site. -/
def layout (c : Site) : List ℕ × ℕ × List ℕ × List ℕ × ℕ :=
  ([normal c,saturated c,join c,stop c],ptr c,(List.range 8).map (word c),
    (List.range 3).map (coin c),byte c 0)

theorem white_layout : layout Shift.white =
    ([682,691,700,724],348,[646,645,644,643,642,641,640,639],[647,648,649],221) := rfl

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

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Exit
