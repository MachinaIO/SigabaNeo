import PE.ExpLUT.Practical.IR.WordDomain
import PE.ExpLUT.Practical.IR.WordScale
import PE.ExpLUT.Practical.IR.BatchCode

/-! Publication and totality of the shared dense preparation from encoded scale bytes. -/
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


open SpectralSampler Source

variable {P : Profile p} {I : Input p} {d : ℕ} {w : FastWords.Inputs}

structure Prepared (P : Profile p) (I : Input p) (d : ℕ) (u : Output) : Prop where
  data : u.data = constants P d
  slots : ∀ j : Fin p.n, Cache P I j (u.bank j).1 (u.bank j).2.matrix

/-- Successful publication is sound even without the admission check. -/
theorem published (hf : bits P = 64) (hr : P.roots = quantizedRoots p d)
    (hd : d ≤ 14) (hn : p.n = 2^(d+1)) (l : FastWords.Loaded w P) (s : ScaleRange P)
    {init : ℕ → Buffer} {u : Output} (pub : value ((packet I d w).batch init) = some u) :
    Prepared P I d u := by
  obtain ⟨data,tg⟩ := batch_slots pub
  have e := Option.some.inj (data.symm.trans (init_words l s hd hn I))
  rw [e] at tg
  exact ⟨e,fun j => cache hf hr I j (init j) _ _ (tg j j.isLt)⟩

def Completes (P : Profile p) (I : Input p) (d : ℕ) (w : FastWords.Inputs) :=
  ∀ init : ℕ → Buffer, ∃ u, value ((packet I d w).batch init) = some u ∧ Prepared P I d u

theorem Domain.whole (o : Domain P I d) (l : FastWords.Loaded w P) (s : ScaleRange P) :
    Completes P I d w := by
  intro init
  have e := init_words l s o.depth o.length I
  have z := (batch_success init e).mpr (fun i hi =>
    o.success (FastWords.scale_correct l o.bits s).2 ⟨i,hi⟩)
  obtain ⟨out,pub⟩ := Option.isSome_iff_exists.mp z
  exact ⟨out,pub,published o.bits o.root o.depth o.length l s pub⟩

theorem small_batch (I : Input small) (h : Admitted smallProfile I.T 340) :
    Completes smallProfile I 3 FastWords.smallBytes :=
  (small_domain I h).whole FastWords.small_loaded small_scale

theorem noisy_batch (I : Input smallNoisy) (h : Admitted noisyProfile I.T 340) :
    Completes noisyProfile I 3 FastWords.smallBytes :=
  (noisy_domain I h).whole FastWords.noisy_loaded noisy_scale

theorem calendar_batch (I : Input calendar) (h : Admitted calendarProfile I.T 21000) :
    Completes calendarProfile I 14 FastWords.calendarBytes :=
  (calendar_domain I h).whole FastWords.calendar_loaded calendar_scale

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
