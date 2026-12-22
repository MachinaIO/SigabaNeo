import PE.ExpLUT.Practical.IR.WordCenter

/-! Shared word program computes the exact finite center transform for every seed panel, including repeats. -/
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

open SpectralSampler Source ConcreteTV ConcreteSpectral
open scoped ComplexConjugate Matrix
variable {P : Profile p} {I : Input p} {d : ℕ} {s γ K L U e : ℝ} {u : Output}


def unpack (p : Params) (a : Centers) (i : Coordinate p) : ℤ := (a (index i.1 i.2)).num

def execute (P : Profile p) (u : Output) (x : Seeds P) :=
  (value (device u P x).centers).map (unpack p)

/-- Includes the bad bit at each returned word, including zeros. -/
theorem Prepared.result (w : Prepared P I d u) (o : OnlineDomain P I d) (x : Seeds P) :
    ∃ cs, value (device u P x).centers = some cs ∧ ∀ i k,
      (cs (index (p:=p) i k)).bad = false ∧
      (cs (index i k)).num = centers I P x (i,k) := by
  let g := device u P x
  obtain ⟨cs,got⟩ := Option.isSome_iff_exists.mp (g.status.mpr (w.ready o x))
  refine ⟨cs,got,?_⟩
  intro i k
  rw [(g.published got).2 _ (index i k).isLt]
  exact w.real o x i k

theorem Prepared.exact (w : Prepared P I d u) (o : OnlineDomain P I d) (x : Seeds P) :
    execute P u x = some (centers I P x) := by
  obtain ⟨cs,got,ok⟩ := w.result o x
  rw [execute,got,Option.map_some]
  exact congrArg some (funext fun i => (ok i.1 i.2).2)

theorem full_panel (o : OnlineDomain P I d) {w : FastWords.Inputs} (loaded : FastWords.Loaded w P)
    (safe : ScaleRange P) (init : ℕ → Buffer) (xs : List (Seeds P)) :
    let state := (packet I d w).panel init (xs.map (samples P))
    (value state).map (List.map (Option.map (unpack p))) =
      some (xs.map (fun x => some (centers I P x))) := by
  obtain ⟨u,ok,c⟩ := o.whole loaded safe init
  dsimp only
  rw [Parameters.reuse,ok,Option.map_some,Option.map_some,List.map_map,List.map_map]
  refine congrArg some (List.map_congr_left fun x _ => ?_)
  exact c.exact o x

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
