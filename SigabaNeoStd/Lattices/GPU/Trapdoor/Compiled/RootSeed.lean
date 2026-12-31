import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootSeedRun

/-!
# The refined reciprocal of the roots kernel

`roots_kernel` divides by twice the selected prime. Line 100 takes a
single-precision reciprocal of that divisor, whose result may be the
correctly rounded word or either neighbour. Lines 101 to 197 refine the word
to the 32-bit reciprocal in register 171. Lines 434 to 514 repeat the
refinement from the registers saved by the first one and leave the same
reciprocal in register 393. Both results are independent of the rounding at
line 100.

| lines | instructions |
| --- | --- |
| 101..117 | shifted estimate, its error and the saved registers |
| 118..169 | corrected estimate |
| 170..197 | remainder test and the final increment |
| 434..485 | corrected estimate from the saved registers |
| 486..514 | remainder test and the final increment |
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {a : Thread} {ρ : SymRegs}

/-- The selected prime. -/
def modulus (aux : Bool) : ℕ := if aux then 1811939329 else 2013265921

/-- The refined reciprocal of twice the prime. -/
def seed (aux : Bool) : ℕ := if aux then 795364312 else 286331151

/-- The correctly rounded float word of the reciprocal of twice the prime. -/
def mid (aux : Bool) : ℕ := if aux then 1058518054 else 1057523849

/-- The estimate that line 103 derives from the float word `r`. -/
private def estimate (r : ℕ) : ℕ := (r*2^9 + 4294966784) % 2^32

/-- The negated error word of lines 104 to 109. -/
private def error (aux : Bool) (r : ℕ) : ℕ :=
  (2^64 - (2*modulus aux*2^32 + estimate r*(2*modulus aux)) % 2^64) % 2^64

/-- The registers of the first refinement that the second one reads. -/
def saved (aux : Bool) (r : ℕ) : SymRegs :=
  [(90,u (estimate r)),(97,u (error aux r % 2^32)),(99,u (error aux r / 2^32)),
    (101,u (if error aux r / 2^32 < 2^31 then estimate r else 0)),
    (104,u (1 - error aux r / 2^63))]

/-- The registers that lines 101 to 197 read. -/
def firstInputs (aux : Bool) (r : ℕ) : SymRegs :=
  [(63,0),(75,u (2*modulus aux)),(80,0),(82,u (2*modulus aux*2^32)),(87,u r)]

/-- The registers besides `saved` that lines 434 to 514 read. -/
def nextInputs (aux : Bool) : SymRegs :=
  [(79,u (2*modulus aux)),(80,0),(182,u (2*modulus aux)),(316,0)]

private def firstWrites (x : ℕ) : Bool := decide (88 ≤ x)

private def nextWrites (x : ℕ) : Bool := decide (327 ≤ x) || decide (x = 108)

private theorem firstGood (aux : Bool) (r : ℕ)
    (hr : r = mid aux - 1 ∨ r = mid aux ∨ r = mid aux + 1) :
    verdict ((roots_kernel.body.drop 101).take 97) (firstInputs aux r)
      ((171,u (seed aux)) :: saved aux r) firstWrites = true := by
  rcases hr with rfl|rfl|rfl <;> cases aux <;> decide +kernel

private theorem nextGood (aux : Bool) (r : ℕ)
    (hr : r = mid aux - 1 ∨ r = mid aux ∨ r = mid aux + 1) :
    verdict ((roots_kernel.body.drop 434).take 81) (nextInputs aux ++ saved aux r)
      [(393,u (seed aux))] nextWrites = true := by
  rcases hr with rfl|rfl|rfl <;> cases aux <;> decide +kernel

/-- Lines 101 to 197: each possible float word is refined to `seed`. The
lines write registers 88 to 171 only. -/
theorem firstSeed (hc : (P.env t).code = roots_kernel.body) (hw : (P.env t).window = 0)
    (aux : Bool) (r : ℕ) (hr : r = mid aux - 1 ∨ r = mid aux ∨ r = mid aux + 1)
    (keep : ∀ x ∈ ρ, x.1 < 88)
    (ha : Abs a 101 ([(63,0),(75,u (2*modulus aux)),(80,0),(82,u (2*modulus aux*2^32)),
      (87,u r)] ++ ρ)) :
    ∃ z, Lane P t R M N a z blank ∧
      Abs z 198 ((171,u (seed aux)) :: (saved aux r ++ (firstInputs aux r ++ ρ))) :=
  jump (pc := 101) (n := 97) (A := firstInputs aux r) ha hc hw (by decide +kernel)
    (firstGood aux r hr) (fun x hx => decide_eq_false (Nat.not_le.mpr (keep x hx)))

/-- Lines 434 to 514: the second refinement returns `seed` again. The lines
write register 108 and registers 327 to 393 only. -/
theorem nextSeed (hc : (P.env t).code = roots_kernel.body) (hw : (P.env t).window = 0)
    (aux : Bool) (r : ℕ) (hr : r = mid aux - 1 ∨ r = mid aux ∨ r = mid aux + 1)
    (keep : ∀ x ∈ ρ, x.1 < 327 ∧ x.1 ≠ 108)
    (ha : Abs a 434 ([(79,u (2*modulus aux)),(80,0),(182,u (2*modulus aux)),(316,0)] ++
      saved aux r ++ ρ)) :
    ∃ z, Lane P t R M N a z blank ∧
      Abs z 515 ((393,u (seed aux)) :: (nextInputs aux ++ saved aux r ++ ρ)) := by
  rw [List.append_assoc] at ha ⊢
  exact jump (pc := 434) (n := 81) (A := nextInputs aux ++ saved aux r) ha hc hw
    (by decide +kernel) (nextGood aux r hr) (fun x hx => by
      have h := keep x hx
      simp only [nextWrites, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega)

/-- Registers that the rest of a state already holds may be dropped from its
front. -/
theorem shadow {A : SymRegs} {pc : ℕ} (h : Abs a pc (A ++ ρ)) (held : Live ρ A) :
    Abs a pc ρ :=
  h.sub fun r v hv => by
    rw [look_append]
    cases hl : look A r with
    | none => exact hv
    | some x => exact (Live.sub held r x hl).symm.trans hv

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
