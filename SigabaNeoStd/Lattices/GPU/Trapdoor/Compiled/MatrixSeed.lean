import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixNormalize

/-!
# The refined reciprocal of the matrix product kernel

Line 942 of `raw_matrix_mul_kernel` takes a single-precision reciprocal of
twice the selected prime, whose result may be the correctly rounded word or
either neighbour. Lines 943 to 1040 refine the word to the 32-bit reciprocal
in register 802. The result is independent of the rounding at line 942.

| lines | instructions |
| --- | --- |
| 943..959 | shifted estimate and its error |
| 960..1011 | corrected estimate |
| 1012..1040 | remainder test and the final increment |
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Roots (modulus seed mid)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ρ : SymRegs}

/-- The registers that lines 943 to 1040 read. -/
private def reads (aux : Bool) (r : ℕ) : SymRegs :=
  [(719,u r),(691,0),(704,u (2*modulus aux)),(705,0),(714,u (2*modulus aux*2^32))]

private def writes (x : ℕ) : Bool := decide (720 ≤ x) || decide (x = 148)

private theorem good (aux : Bool) (r : ℕ)
    (hr : r = mid aux - 1 ∨ r = mid aux ∨ r = mid aux + 1) :
    Roots.verdict ((raw_matrix_mul_kernel.body.drop 943).take 98) (reads aux r)
      [(802,u (seed aux)),(803,0)] writes = true := by
  rcases hr with rfl|rfl|rfl <;> cases aux <;> decide +kernel

/-- Lines 943 to 1040: each possible float word is refined to `seed`. The
lines write register 148 and registers 720 to 803 only. -/
theorem reseed (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (aux : Bool) (x r : ℕ)
    (hr : r = mid aux - 1 ∨ r = mid aux ∨ r = mid aux + 1)
    (keep : ∀ y ∈ ρ, y.1 < 720 ∧ y.1 ≠ 148)
    (h : Abs s 943 ((719,u r)::(normalized aux x ++ ρ))) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 1041 ((802,u (seed aux))::(803,0)::(719,u r)::(normalized aux x ++ ρ)) := by
  have held : Live ((719,u r)::(normalized aux x ++ ρ)) (reads aux r) :=
    ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  have start : Abs s 943 (reads aux r ++ (719,u r)::(normalized aux x ++ ρ)) :=
    h.sub fun k v hv => by
      rw [Roots.look_append] at hv
      cases hl : look (reads aux r) k with
      | none =>
        rw [hl] at hv
        exact hv
      | some y =>
        rw [hl] at hv
        cases hv
        exact held.sub k _ hl
  have fixed : (normalized aux x).all (fun y => !writes y.1) = true := rfl
  obtain ⟨z,lane,hz⟩ := Roots.jump (R := R) (M := M) (N := N) (pc := 943) (n := 98)
    (A := reads aux r) start hc hw (by decide +kernel) (good aux r hr) (fun y hy => by
      rcases List.mem_cons.mp hy with first|later
      · rw [first]
        rfl
      · rcases List.mem_append.mp later with hn|hk
        · simpa using List.all_eq_true.mp fixed _ hn
        · have := keep _ hk
          simp only [writes,Bool.or_eq_false_iff,decide_eq_false_iff_not]
          omega)
  refine ⟨z,lane,hz.sub fun k v hv => ?_⟩
  change look ([(802,u (seed aux)),(803,0)] ++ (719,u r)::(normalized aux x ++ ρ)) k = some v
    at hv
  rw [Roots.look_append] at hv
  rw [Roots.look_append,Roots.look_append]
  cases ho : look [(802,u (seed aux)),(803,0)] k with
  | some y =>
    rw [ho] at hv
    exact hv
  | none =>
    rw [ho] at hv
    have old : look ((719,u r)::(normalized aux x ++ ρ)) k = some v := hv
    cases hl : look (reads aux r) k with
    | none => exact hv
    | some y =>
      rw [held.sub k y hl] at old
      cases old
      rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
