import PE.ExpLUT.Practical.IR.WordCenters
import PE.ExpLUT.Practical.Source.ExactCap.Profiles

/-! Compile three guarded direct word profiles, including the integer admission test. -/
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


theorem small_bounds (P : Profile p) (I : Input p) (hf : bits P = 64)
    (hs : p.sigma = small.sigma) (hr : P.roundingStd = trapdoorStdDev)
    (hg : P.gadgetStd = (1024+1:ℚ)*trapdoorStdDev) (hn : p.n = 16)
    (hm : p.mBar = 126) (hk : p.tau = 21)
    (ht : Table P 3 (4/10^18)) (roots : P.roots = quantizedRoots p 3)
    (sur : Surrogate P) (h : Admitted P I.T 340) : OnlineDomain P I 3 := by
  have o := domain16 P I hf hs hr hg hn hm hk ht roots h
  obtain ⟨b,r,x,_⟩ := small_raw P hf hs hr hg
  exact online_domain o (small_core P hf hs hr hg hn hm hk).1 h sur ht
    (by norm_num [hn]) (by omega) (by omega)
    (by norm_num [pre,localCost,Convolution.variance,hs,hr,small,trapdoorStdDev])
    (by norm_num [b]) (by norm_num [x]) (by norm_num [r])

theorem calendar_bounds (P : Profile p) (I : Input p) (hf : bits P = 64)
    (hs : p.sigma = calendar.sigma) (hr : P.roundingStd = trapdoorStdDev)
    (hg : P.gadgetStd = (4096+1:ℚ)*trapdoorStdDev) (hn : p.n = 32768)
    (hm : p.mBar = 265) (hk : p.tau = 30)
    (ht : Table P 14 (16/10^14)) (roots : P.roots = quantizedRoots p 14)
    (sur : Surrogate P) (h : Admitted P I.T 21000) : OnlineDomain P I 14 := by
  have o := domain32768 P I hf hs hr hg hn hm hk ht roots h
  obtain ⟨b,r,x,_⟩ := calendar_raw P hf hs hr hg
  exact online_domain o (calendar_core P hf hs hr hg hn hm hk).1 h sur ht
    (by norm_num [hn]) (by omega) (by omega)
    (by norm_num [pre,localCost,Convolution.variance,hs,hr,calendar,trapdoorStdDev])
    (by norm_num [b]) (by norm_num [x]) (by norm_num [r])

/-- Parameters for the exact-integer admission check and the physical
read of scale bytes. The table and trap are never chosen at a draw. -/
structure Settings (P : Profile p) where
  depth : ℕ
  bytes : FastWords.Inputs
  accepts : Trap p → Bool

structure Certified {P : Profile p} (q : Settings P) : Prop where
  loaded : FastWords.Loaded q.bytes P
  safe : ScaleRange P
  domain : ∀ I : Input p, q.accepts I.T = true → OnlineDomain P I q.depth

theorem certified {bytes : FastWords.Inputs} {gate : Trap p → Bool}
    (lh : FastWords.Loaded bytes P) (sr : ScaleRange P)
    (spec : ∀ t : Trap p, gate t = true ↔ Admitted P t s)
    (range : ∀ I : Input p, Admitted P I.T s → OnlineDomain P I d) :
    Certified (P:=P) ⟨d,bytes,gate⟩ :=
  ⟨lh,sr,fun I h => range I ((spec I.T).mp h)⟩

def smallSettings : Settings smallProfile :=
  ⟨3,FastWords.smallBytes,fun t => ExactCap.smallTest (Source.centered t)⟩

theorem small_certified : Certified smallSettings := by
  exact certified (p:=small) (P:=smallProfile) (d:=3)
    (bytes:=FastWords.smallBytes) (gate:=fun t => ExactCap.smallTest (Source.centered t))
    (s:=340) FastWords.small_loaded small_scale ExactCap.small_iff
    (fun I => small_bounds smallProfile I rfl rfl rfl rfl rfl rfl rfl small_table_bound rfl small_surrogate)

def noisySettings : Settings noisyProfile :=
  ⟨3,FastWords.smallBytes,fun t => ExactCap.smallTest (Source.centered t)⟩

theorem noisy_certified : Certified noisySettings := by
  exact certified (p:=smallNoisy) (P:=noisyProfile) (d:=3)
    (bytes:=FastWords.smallBytes) (gate:=fun t => ExactCap.smallTest (Source.centered t))
    (s:=340) FastWords.noisy_loaded noisy_scale ExactCap.noisy_iff
    (fun I => small_bounds noisyProfile I rfl rfl rfl rfl rfl rfl rfl noisy_table_bound rfl noisy_surrogate)

def calendarSettings : Settings calendarProfile :=
  ⟨14,FastWords.calendarBytes,fun t => ExactCap.calendarTest (Source.centered t)⟩

theorem calendar_certified : Certified calendarSettings := by
  exact certified (p:=calendar) (P:=calendarProfile) (d:=14)
    (bytes:=FastWords.calendarBytes) (gate:=fun t => ExactCap.calendarTest (Source.centered t))
    (s:=21000) FastWords.calendar_loaded calendar_scale ExactCap.calendar_iff
    (fun I => calendar_bounds calendarProfile I rfl rfl rfl rfl rfl rfl rfl calendar_table_bound rfl calendar_surrogate)

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
