import PE.ExpLUT.Practical.IR.WordSuccess
import PE.ExpLUT.Practical.FastWords.Accumulate

/-! The scalar loop visits exactly the increasing indices of the admitted transform. All trap coefficients fit in signed storage. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open FixedPoint FastTransform


theorem fold_twin {n : ℕ} (f : ℕ → _root_.ExpLUT.LDL.Program C) (g : Fin n → FastWords.C)
    (h : ∀ i : Fin n, Twins (value (f i.val)) (g i)) :
    Twins (value (_root_.ExpLUT.LDL.accumulate f n)) (FastWords.accumulate FastWords.c0 g Finset.univ) := by
  unfold FastWords.accumulate
  rw [Fin.sort_univ]
  induction n with
  | zero => exact twin_zero
  | succ n ih =>
    have start := ih (fun i => g i.castSucc) (fun i => h i.castSucc)
    rw [List.finRange_succ_last,List.foldl_append,List.foldl_map,List.foldl_cons,List.foldl_nil,
      _root_.ExpLUT.LDL.accumulate,value_seq,value_seq]
    exact start.plus (h (Fin.last n))

open SpectralSampler Source ConcreteSpectral

structure Domain (P : Profile p) (I : Input p) (d : ℕ) : Prop where
  bits : SpectralSampler.bits P = 64
  bound : rawEnergy I.T ≤ 116000^2
  depth : d ≤ 14
  length : p.n = 2^(d+1)
  root : P.roots = quantizedRoots p d
  unit : ∀ i j, ‖P.roots i j‖ ≤ 2
  slot : ∀ j k i, ‖block I P j k i‖ ≤ 22000
  gram : ∀ j, GramRange P (block I P j)
  pivot : ∀ j, let A := LDL.assemble 64 (base P) (alpha P) (block I P j)
               PivotRange A (LDL.factor 64 A)

variable {P : Profile p} {I : Input p} {d : ℕ}

theorem Domain.small (d' : Domain P I d) (a : Fin p.mBar) (k : Fin p.tau) (i : Fin p.n) :
    (I.T a k i).valMinAbs.natAbs < FastWords.R := by
  have hh := trap_input I.T d'.bound a k i
  change |((I.T a k i).valMinAbs : ℝ)| ≤ 116000 at hh
  have u : |(I.T a k i).valMinAbs| ≤ 116000 := by exact_mod_cast hh
  have b := abs_le.mp u
  unfold FastWords.R FixedPoint.Limbs.radix
  omega

theorem Domain.length_bound (d' : Domain P I d) : (p.n : ℝ) ≤ 32768 := by
  have a : p.n ≤ 2^15 := d'.length.trans_le (Nat.pow_le_pow_right (by decide) (by have := d'.depth; omega))
  exact_mod_cast a

theorem Domain.trap_int (d' : Domain P I d) (k : Fin p.tau) (a : Fin p.mBar) (i : Fin p.n) :
    FastWords.Rep (FastWords.Q.int (I.T a k i).valMinAbs) (trapRow I.T a k i) :=
  FastWords.repInt (d'.small a k i)

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
