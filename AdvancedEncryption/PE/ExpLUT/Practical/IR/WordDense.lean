import PE.ExpLUT.Practical.IR.WordSlot

/-! Decoded dense PEIR factor words coincide with the actual spectral sampler's offline map for every published slot. -/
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

open FastTransform SpectralSampler FixedPoint
open scoped ComplexConjugate
variable {P : Profile p} {d : ℕ}

theorem read_entry (hf : bits P = 64) (hr : P.roots = quantizedRoots p d)
    (I : Input p) (j : Fin p.n) (a b : Fin p.mBar) :
    readC (directEntry P I d j a b) =
      (if a = b then (base P:ℂ) else 0) -
      LDL.roundC 64 ((∑ k, LDL.times 64 (block I P j k a) (conj (block I P j k b))) * alpha P) := by
  simp only [directEntry,read_minus,read_scale,read_alpha hf,read_sum,read_mul,read_adj,
    read_direct hf hr,read_realC]
  split
  · rw [read_base hf]
  · simp [decode]

theorem read_matrix (hf : bits P = 64) (hr : P.roots = quantizedRoots p d)
    (I : Input p) (j : Fin p.n) :
    IntegerLDL.matrix 64 (directMatrix P I d j) =
      LDL.assemble 64 (base P) (alpha P) (block I P j) := by
  funext a b
  change readC (directMatrix P I d j a b) = _
  unfold directMatrix LDL.assemble LDL.mirror
  dsimp only
  split
  · rename_i h
    rw [read_realC]
    have e := read_entry hf hr I j a b
    rw [ite_eq_left h] at e
    exact congrArg (fun z : ℂ => (z.re:ℂ)) e
  · rename_i h
    split
    · simpa only [ite_eq_right h] using read_entry hf hr I j a b
    · rw [read_adj,read_entry hf hr]

theorem read_factor (hf : bits P = 64) (hr : P.roots = quantizedRoots p d)
    (I : Input p) (j : Fin p.n) :
    IntegerLDL.factors 64 (Sampler.eliminate 64 (ExpLUTIR.Micro.factor p.mBar)
      (directMatrix P I d j)) = offline I P j := by
  rw [Sampler.numerical,read_matrix hf hr,SpectralSampler.offline,hf]

abbrev Buffer := _root_.ExpLUT.LDL.Matrix

def Cache (P : Profile p) (I : Input p) (j : Fin p.n) (t g : Buffer) : Prop :=
  (∀ k : Fin p.tau, ∀ a : Fin p.mBar, (t (a.val*p.tau+k.val)).valid ∧
    readC (numbers (t (a.val*p.tau+k.val))) = block I P j k a) ∧
  (∀ a b : Fin p.mBar, (g (a.val*p.mBar+b.val)).valid ∧
    readC (numbers (g (a.val*p.mBar+b.val))) =
      LDL.scaled (bits P) ((offline I P j).D b) ((offline I P j).L b a))

theorem factor_output (hf : bits P = 64) (hr : P.roots = quantizedRoots p d)
    (I : Input p) (j : Fin p.n) (init t g : Buffer)
    (pub : (denseSlot P I d j).publish init = some (t,g)) (a b : Fin p.mBar) :
    (g (a.val*p.mBar+b.val)).valid ∧
    readC (numbers (g (a.val*p.mBar+b.val))) =
      LDL.scaled (bits P) ((offline I P j).D b) ((offline I P j).L b a) := by
  let s := denseSlot P I d j
  obtain ⟨tg,done⟩ := (s.publish_iff init t g).mp pub
  have r := physical_factor (slot_stores s init)
  rw [tg,done] at r
  have ok := r.status.mp rfl
  have eq := r.result rfl a a.isLt b b.isLt
  change g (a.val*p.mBar+b.val) = resultMatrix p.mBar (gramMatrix s) a b at eq
  have cols := (dense_tail P I d j).eliminate (ExpLUTIR.Micro.factor p.mBar)
  obtain ⟨v,h⟩ := cols.scaled ok a b
  rw [eq]
  refine ⟨v,?_⟩
  dsimp only [s]
  rw [h,readC,IntegerLDL.scaled_eq _ _ _ _ (cols.root ok.1 b).1.le,
    read_factor hf hr I j,hf]

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
