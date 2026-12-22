import PE.ExpLUT.Practical.IR.WordAssembly
import PE.ExpLUT.Practical.Source.Profiles

/-! Recover the direct-transform domain from the same executable spectral test used by the finite protocol. -/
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


open SpectralSampler Source ConcreteSpectral

variable {I : Input p} {P : Profile p} {s γ K L e : ℝ} {d : ℕ}

theorem domain (c : Scalars P s γ K L) (h : Admitted P I.T s)
    (t : Table P d e) (hd : d ≤ 14) (hr : P.roots = quantizedRoots p d)
    (hm : p.mBar ≤ 265) (hk : p.tau ≤ 30) (hs : s^2 ≤ 22000^2)
    (hu : rawEnergy I.T ≤ 116000^2) (hg : 10^10 ≤ γ) (hb : |base P| ≤ 162000000000000000)
    (ha : |alpha P| ≤ 352000000) : Domain P I d := by
  have r (j : Fin p.n) : LDL.SpectralBound (block I P j) s := h j
  refine ⟨c.f,hu,hd,by rw [t.size,pow_succ,mul_comm],hr,?_,?_,
    fun j => gram_of_spectrum (r j) hs hk P hb ha,fun j =>
      schur_of_spectrum c (r j) hm hg ((le_abs_self _).trans hb)⟩
  · intro j i
    apply (norm_le_norm_sub_add _ (idealRoots p d j i)).trans
    have eq : ‖idealRoots p d j i‖ = 1 := by simp [idealRoots,norm_pow,unit_root]
    linarith [t.near j i,t.small]
  · intro j k i
    exact le_of_sq_le_sq ((en_component _ i).trans ((spectral_row (r j) k).trans hs)) (by norm_num)

theorem domain16 (P : Profile p) (I : Input p) (hf : bits P = 64) (hs : p.sigma = small.sigma)
    (hr : P.roundingStd = trapdoorStdDev) (hg : P.gadgetStd = (1024+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 16) (hm : p.mBar = 126) (hk : p.tau = 21)
    (ht : Table P 3 (4/10^18)) (roots : P.roots = quantizedRoots p 3)
    (h : Admitted P I.T 340) : Domain P I 3 := by
  have c := (small_core P hf hs hr hg hn hm hk).1
  have q := (small_numbers P hf hs hr hg hn hm hk ht).check I.T h
  obtain ⟨b,_,_,a⟩ := small_raw P hf hs hr hg
  exact domain c h ht (by decide) roots (by omega) (by omega) (by norm_num)
    (q.size.trans (by norm_num)) (by norm_num) (by norm_num [b]) (by norm_num [a])

theorem domain32768 (P : Profile p) (I : Input p) (hf : bits P = 64) (hs : p.sigma = calendar.sigma)
    (hr : P.roundingStd = trapdoorStdDev) (hg : P.gadgetStd = (4096+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 32768) (hm : p.mBar = 265) (hk : p.tau = 30)
    (ht : Table P 14 (16/10^14)) (roots : P.roots = quantizedRoots p 14)
    (h : Admitted P I.T 21000) : Domain P I 14 := by
  have c := (calendar_core P hf hs hr hg hn hm hk).1
  have q := (calendar_numbers P hf hs hr hg hn hm hk ht).check I.T h
  obtain ⟨b,_,_,a⟩ := calendar_raw P hf hs hr hg
  exact domain c h ht (by decide) roots (by omega) (by omega) (by norm_num)
    q.size (by norm_num) (by norm_num [b]) (by norm_num [a])

theorem small_domain (I : Input small) (h : Admitted smallProfile I.T 340) :
    Domain smallProfile I 3 := domain16 _ I rfl rfl rfl rfl rfl rfl rfl small_table_bound rfl h

theorem noisy_domain (I : Input smallNoisy) (h : Admitted noisyProfile I.T 340) :
    Domain noisyProfile I 3 := domain16 _ I rfl rfl rfl rfl rfl rfl rfl noisy_table_bound rfl h

theorem calendar_domain (I : Input calendar) (h : Admitted calendarProfile I.T 21000) :
    Domain calendarProfile I 14 :=
  domain32768 _ I rfl rfl rfl rfl rfl rfl rfl calendar_table_bound rfl h

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
