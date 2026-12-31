import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixLoop
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixSetup
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixBarrier
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixHeader

/-!
# From the initial modulus to the partial sum at the CTA barrier

This segment follows the skipped-loop and nonempty-loop paths. The
reciprocal at line 93 and any further reciprocal of the reduction use
the PTX rounding relation independently.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Roots (modulus)
open Transform Finset

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {a : Bool} {inner cols row col limb lane k start : ℕ}
  {x y : Fin inner → ℕ}

theorem one_lt (a : Bool) : 1 < modulus a := by cases a <;> decide

theorem slice_lt (a : Bool) (hm : inner ≤ 196)
    (hx : ∀ j, x j < modulus a) (hy : ∀ j, y j < modulus a) (i : ℕ) :
    Dot.slice (modulus a) x y i < modulus a := by
  rw [Dot.slice_eq (one_lt a) (Roots.modulus_lt _) hm hx hy]
  exact Nat.mod_lt _ (modPositive a)

theorem subtotal_lt (a : Bool) (hm : inner ≤ 196)
    (hx : ∀ j, x j < modulus a) (hy : ∀ j, y j < modulus a) (i : ℕ) :
    subtotal x y i inner < 2^100 := by
  calc
    _ ≤ (range inner).card • 2^62 := sum_le_card_nsmul _ _ _
      fun _ _ => Dot.term_lt (modPositive a) (Roots.modulus_lt _) hx hy _
    _ < 2^100 := by rw [card_range,smul_eq_mul]; omega

theorem addTerms (hc : (P.env t).code = raw_matrix_mul_kernel.body) (hw : (P.env t).window = 0)
    (h : Factors (P.env t) R M a inner cols row col limb k x y)
    (hs : Abs s (loopPc start inner) (loopRegs a inner cols row col limb lane start k start 0 0)) :
    Choice.Path P t R M N (fun z => Abs z 1274
      (barIn (Dot.slice (modulus a) x y start) (modulus a) limb lane start k row col)) s blank := by
  obtain ⟨_,l,hl⟩ := terms (N := N) hc hw h inner (by omega) (by omega) (by omega) hs
  rw [Nat.zero_add] at hl
  rw [Dot.slice_eq (one_lt a) (Roots.modulus_lt _) h.inner_le h.xlt h.ylt]
  exact .before l (reduce (ρ := location limb lane start k row col) hc hw a
    (subtotal_lt a h.inner_le h.xlt h.ylt start) (by simp [location]) hl)

/-- A 64 by 4 block partitions the summands by their index modulo four. -/
theorem partialSum (hc : (P.env t).code = raw_matrix_mul_kernel.body) (hw : (P.env t).window = 0)
    (h : Factors (P.env t) R M a inner cols row col limb k x y) (hi : start < 4)
    (hs : Abs s 40 (header inner cols (modulus a) start row col limb lane k)) :
    Choice.Path P t R M N (fun z => Abs z 1274
      (barIn (Dot.slice (modulus a) x y start) (modulus a) limb lane start k row col)) s blank := by
  have hm := h.inner_le
  obtain ⟨_,l,hl⟩ := setup (ρ := [(0,u limb),(3,u lane),(23,u k)]) (R := R) (M := M) (N := N)
    hc hw a hi (by omega) (by simp) hs
  refine .before l ?_
  simp only [setupExit,setupRegs] at hl
  split at hl
  · rename_i pos
    refine Roots.reciprocal (d := 92) (i := 88) a hl hc rfl rfl ?_
    intro r _ z hz
    let extra := [(91,u 0),(58,u start),(56,63),(10,u inner)] ++
      remaining a inner cols row col limb lane start k
    obtain ⟨_,l',hz'⟩ := setupClear (R := R) (M := M) (N := N) (ρ := extra)
      hc hw rfl (by simp [extra,remaining,location]) (hz.sub (Live.sub (by live)))
    refine .before l' (addTerms (lane := lane) (start := start) hc hw h ?_)
    simp only [loopPc,loopRegs,pos,↓reduceIte]
    exact hz'.sub (Live.sub (by live))
  · rename_i neg
    refine addTerms (lane := lane) (start := start) hc hw h ?_
    simp only [loopPc,loopRegs,ite_eq_right neg]
    exact hl.sub (Live.sub (by live))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
