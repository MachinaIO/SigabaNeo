import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootQuotient
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ReciprocalPath
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixSeed
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixRemainder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixRemainderReturn

/-!
# Both paths from the wide matrix accumulator to the shared partial
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Roots (modulus seed mid)
open WideDivision (Site)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {z : Thread} {ρ : SymRegs} {x : ℕ}

theorem frame_low (keep : ∀ r ∈ ρ, r.1 < 41) : ∀ r ∈ ρ, decide (41 ≤ r.1) = false :=
  fun r hr => decide_eq_false (Nat.not_le.mpr (keep r hr))

theorem modPositive (aux : Bool) : 0 < modulus aux := by cases aux <;> decide

/-- The quotient digit is dead on this path. The four remainder digits
are shifted back by 97 positions to recover `x % p`. -/
theorem wideEnd (code : (P.env t).code = raw_matrix_mul_kernel.body) (win : (P.env t).window = 0)
    (aux : Bool) (hx : x < 2^100) (keep : ∀ r ∈ ρ, r.1 < 41)
    (h : Abs z 1041 (Site.matrix.initial
      (WideDivision.window (2*modulus aux) (seed aux) 0 0 (shifted x 1) (shifted x 0))
      0 (u (shifted x 3)) (u (shifted x 2)) ++ ((41,u (modulus aux))::ρ))) :
    ∃ y, Lane P t R M N z y blank ∧
      Abs y 1274 ((60,u (x % modulus aux))::(41,u (modulus aux))::ρ) := by
  have free : ∀ r ∈ (41,u (modulus aux))::ρ, r.1 < 60 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact (by decide : 41 < 60)
    · exact (keep r hr).trans (by decide)
  have frame : ∀ r ∈ (41,u (modulus aux))::ρ, Site.matrix.uses r.1 = false := by
    intro r hr
    have lt := free r hr
    simp only [Site.uses,Bool.or_eq_false_iff,Bool.and_eq_false_iff,
      beq_eq_false_iff_ne,decide_eq_false_iff_not]
    omega
  obtain ⟨m,l,hm⟩ := WideDivision.four (s := .matrix) (R := R) (M := M) (N := N)
    code win frame (Roots.valid_seed aux) (shifted_lt x 3) (shifted_lt x 2)
      (shifted_lt x 1) (shifted_lt x 0) h
  rw [WideDivision.residue,shifted_sum hx] at hm
  obtain ⟨y,ly,hy⟩ := leave (R := R) (M := M) (N := N) (x := x) code win
    (modPositive aux) (Roots.modulus_lt aux) free hm
  exact ⟨y,l.before ly,hy⟩

theorem reduceWide (code : (P.env t).code = raw_matrix_mul_kernel.body) (win : (P.env t).window = 0)
    (aux : Bool) (hx : x < 2^100) (keep : ∀ r ∈ ρ, r.1 < 41)
    (h : Abs z 911 (product aux x ++ ((56,63)::ρ))) :
    Choice.Path P t R M N
      (fun y => Abs y 1274 ((60,u (x % modulus aux))::(41,u (modulus aux))::ρ)) z blank := by
  have low : ∀ r ∈ (56,(63 : UInt64))::ρ, r.1 < 688 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · decide
    · exact (keep r hr).trans (by decide)
  obtain ⟨m,l,hm⟩ := normalizeAll (R := R) (M := M) (N := N) code win aux hx low h
  refine .before l (Roots.reciprocal (d := 719) (i := 718) aux hm code rfl rfl ?_)
  intro r hr w hw
  have preserved : ∀ i ∈ product aux x ++ (56,63)::ρ, i.1 < 720 ∧ i.1 ≠ 148 := by
    simp only [product,List.cons_append,List.nil_append,List.forall_mem_cons]
    refine ⟨by decide,by decide,by decide,by decide,?_⟩
    intro i hi
    have := keep i hi
    omega
  obtain ⟨p,lp,hp⟩ := reseed (R := R) (M := M) (N := N) code win aux x r hr preserved hw
  have reg : Abs p 1041 (Site.matrix.initial
      (WideDivision.window (2*modulus aux) (seed aux) 0 0 (shifted x 1) (shifted x 0))
      0 (u (shifted x 3)) (u (shifted x 2)) ++ ((41,u (modulus aux))::ρ)) := by
    let held : SymRegs := [(802,u (seed aux)),(803,0),(719,u r)] ++ normalized aux x ++
      product aux x ++ [(56,63)]
    let init := Site.matrix.initial
      (WideDivision.window (2*modulus aux) (seed aux) 0 0 (shifted x 1) (shifted x 0))
      0 (u (shifted x 3)) (u (shifted x 2))
    exact hp.sub (WideDivision.append_live (σ := held)
      (B := init ++ [(41,u (modulus aux))]) (by live) rfl (frame_low keep))
  obtain ⟨y,ly,hy⟩ := wideEnd (R := R) (M := M) (N := N) code win aux hx keep reg
  exact .plain (lp.before ly) hy

/-- In the single-word case the compiled fast path avoids the second
reciprocal. Otherwise all admitted roundings give the same register 60. -/
theorem reduce (code : (P.env t).code = raw_matrix_mul_kernel.body) (win : (P.env t).window = 0)
    (aux : Bool) (hx : x < 2^100) (keep : ∀ r ∈ ρ, r.1 < 41)
    (h : Abs z 907 (product aux x ++ ((56,63)::ρ))) :
    Choice.Path P t R M N
      (fun y => Abs y 1274 ((60,u (x % modulus aux))::(41,u (modulus aux))::ρ)) z blank := by
  obtain ⟨m,l,hm⟩ := enterFrame (ρ := ρ) (x := x) (R := R) (M := M) (N := N) code win
    (modPositive aux) (Roots.modulus_lt aux) hx (fun i hi => (keep i hi).trans (by decide)) h
  split at hm
  · exact .before l (reduceWide code win aux hx keep hm)
  · refine .plain l ?_
    exact hm.sub (WideDivision.append_live
      (σ := [(60,u (x % modulus aux)),(41,u (modulus aux)),(61,u (x%2^64)),(62,u (x/2^64)),(56,63)])
      (B := [(60,u (x % modulus aux)),(41,u (modulus aux))]) (by live) rfl (frame_low keep))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
