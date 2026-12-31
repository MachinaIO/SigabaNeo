import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetWinnerSteps

/-!
# The two winner selections of a round of `gadget_kernel`

The decoded body holds the code of `Site.code` twice.

* Instructions 397 to 406 follow the vote of instruction 396. They read the
  ballot from register 345 and the candidate from register 210, and write
  registers 346 to 355. A group without a vote branches to instruction 2489.
  Otherwise the lane reaches the shuffle of instruction 407.
* Instructions 2855 to 2864 follow the vote of instruction 2854. They read
  the ballot from register 2553 and the candidate from register 2402, and
  write registers 2554 to 2563. A group without a vote branches to
  instruction 4955. Otherwise the lane reaches the shuffle of instruction
  2865.

Both sites read the mask `255 << g` from register 190, the position `g` of
the group from register 188 and the round counter `k` from register 193.
With a winner `w` the lane holds `w` in register 350 or 2558, `k+w+1` in
register 352 or 2560, the low and high words of the candidate in registers
353 and 354 or 2561 and 2562 and the shuffle control 6175 in register 355
or 2563.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Winner
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ρ : SymRegs} {g k : ℕ} {v x : UInt64}

/-- The selection after the vote of instruction 396. -/
def first : Site := ⟨397,2489,345,210,346⟩

/-- The selection after the vote of instruction 2854. -/
def second : Site := ⟨2855,4955,2553,2402,2554⟩

theorem first_code : first.Code gadget_kernel.body := rfl

theorem second_code : second.Code gadget_kernel.body := rfl

theorem first_fresh : first.Fresh := by decide

theorem second_fresh : second.Fresh := by decide

/-- Instructions 397 to 406 on any ballot word. -/
theorem select₁ (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hg : g+8 ≤ 32) (hk : k+8 < 2^32) (h : Abs s 397 ρ)
    (live : Live ρ (first.operands v g k x)) :
    ∃ y σ, Lane P t R M N s y blank ∧
      Abs y (if winner v.toNat g = 8 then 2489 else 407) σ ∧
      (winner v.toNat g < 8 → Live σ (first.results (winner v.toNat g) k x)) ∧
      ∀ r, r < 346 ∨ 355 < r → look σ r = look ρ r :=
  select first_code first_fresh hc hw hg hk h live

/-- Instructions 2855 to 2864 on any ballot word. -/
theorem select₂ (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hg : g+8 ≤ 32) (hk : k+8 < 2^32) (h : Abs s 2855 ρ)
    (live : Live ρ (second.operands v g k x)) :
    ∃ y σ, Lane P t R M N s y blank ∧
      Abs y (if winner v.toNat g = 8 then 4955 else 2865) σ ∧
      (winner v.toNat g < 8 → Live σ (second.results (winner v.toNat g) k x)) ∧
      ∀ r, r < 2554 ∨ 2563 < r → look σ r = look ρ r :=
  select second_code second_fresh hc hw hg hk h live

/-- Instructions 397 to 406 on the word of the ballot `V`. -/
theorem word₁ (V : ℕ) (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hg : g+8 ≤ 32) (hk : k+8 < 2^32) (h : Abs s 397 ρ)
    (live : Live ρ (first.operands (u V) g k x)) :
    ∃ y σ, Lane P t R M N s y blank ∧
      Abs y (if winner V g = 8 then 2489 else 407) σ ∧
      (winner V g < 8 → Live σ (first.results (winner V g) k x)) ∧
      ∀ r, r < 346 ∨ 355 < r → look σ r = look ρ r :=
  select_word V first_code first_fresh hc hw hg hk h live

/-- Instructions 2855 to 2864 on the word of the ballot `V`. -/
theorem word₂ (V : ℕ) (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hg : g+8 ≤ 32) (hk : k+8 < 2^32) (h : Abs s 2855 ρ)
    (live : Live ρ (second.operands (u V) g k x)) :
    ∃ y σ, Lane P t R M N s y blank ∧
      Abs y (if winner V g = 8 then 4955 else 2865) σ ∧
      (winner V g < 8 → Live σ (second.results (winner V g) k x)) ∧
      ∀ r, r < 2554 ∨ 2563 < r → look σ r = look ρ r :=
  select_word V second_code second_fresh hc hw hg hk h live

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Winner
