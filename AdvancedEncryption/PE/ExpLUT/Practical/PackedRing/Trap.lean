import PE.ExpLUT.Practical.PackedRing.Convolution
import PE.ExpLUT.Practical.FiniteSampler
import PE.ExpLUT.Practical.PracticalTables

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
open PreimageSampling BlockSampler BlockSampler.IntegerTable FinitePE Cslib.Probability

theorem trial_exists (T : Table) (r : ℕ) {z : ℤ}
    (h : some z ∈ (CDT.Block.retry T.bins 64 r).support) :
    ∃ u, CDT.Block.attempt T.bins 64 u = some z := by
  induction r with
  | zero => simp [CDT.Block.retry] at h
  | succ r ih =>
    rw [CDT.Block.retry,PMF.mem_support_bind_iff] at h
    obtain ⟨_|y,hy,he⟩ := h
    · exact ih he
    · simp only [PMF.mem_support_pure_iff,Option.some.injEq] at he
      obtain ⟨u,_,hu⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact ⟨u,he.symm ▸ hu⟩

theorem tape_retry (T : Table) (r : ℕ) (tape : List Bool) :
    (FiniteSampler.retries T r).read tape ∈ (CDT.Block.retry T.bins 64 r).support := by
  induction r generalizing tape with
  | zero => simp [CDT.Block.retry,FiniteSampler.retries,FiniteSampler.Draw.constant]
  | succ r ih =>
    rw [CDT.Block.retry,PMF.mem_support_bind_iff]
    let a := (FiniteSampler.one T).read (tape.take (FiniteSampler.one T).size)
    have ha : a ∈ (CDT.Block.trial T.bins 64).support := by
      rw [CDT.Block.trial,PMF.mem_support_map_iff]
      exact ⟨_,PMF.mem_support_uniformOfFintype _,rfl⟩
    refine ⟨a,ha,?_⟩
    simp only [FiniteSampler.retries,FiniteSampler.Draw.thenRead]
    unfold a
    cases (FiniteSampler.one T).read (tape.take (FiniteSampler.one T).size) with
    | none => exact ih _
    | some z => simp

def trapParams (f : Factors) : Parameters := ⟨0,⌊calendar.sigmaT*unit⌋₊,f⟩

theorem narrow_pos (A : Parameters) (h : IntegerTable.Valid A) (hs : shift A = 0)
    {z : ℤ} (hz : some z ∈ (draw (table A h)).support) : 0 < IntegerTable.weight A z := by
  obtain ⟨u,hu⟩ := trial_exists (table A h) 128 hz
  let w := (table A h).bins.weights
  let i := (w.ranked 64).lookup u.1
  have hi : 0 < bin A i := by
    let t := w.ranked 64
    have hh : i ∈ t.hits u.1 := Finset.min'_mem _ _
    have hm := (Finset.mem_filter.mp hh).1
    obtain ⟨hl,hr⟩ := (w.lookup_rank 64 u.1 i hm).mp rfl
    rw [w.cumulative_succ i hm] at hr
    change 0 < w.w i;omega
  have hne : i ≠ 2*(half A:ℤ) := fun he => by simp [bin,he] at hi
  rw [bin,ite_eq_right hne,hs] at hi
  simp only [CDT.Block.attempt,CDT.Weights.findBin_eq,table,hs,pow_zero,Nat.mod_one,Nat.cast_one,Nat.cast_zero,
    mul_one,add_zero,true_or,ite_true,Option.some.injEq] at hu
  rw [← hu]
  simp only [pow_zero,mul_one] at hi
  exact hi

theorem trap_bound (f : Factors) (h : IntegerTable.Valid (trapParams f)) {z : ℤ}
    (hz : some z ∈ (draw (table (trapParams f) h)).support) : |z| ≤ 48 := by
  have hs : (trapParams f).sigma = 84449194369442332672 := by
    change ⌊trapdoorStdDev*(2^64:ℕ)⌋₊ = _
    norm_num [trapdoorStdDev]
  have hsh : shift (trapParams f) = 0 := by rw [shift,hs];decide
  have hp := narrow_pos _ h hsh hz
  by_contra hn
  apply hp.ne'
  apply above_cutoff
  change 10*unit ≤ (z*unit-0).natAbs*(unit^2/(trapParams f).sigma)/unit
  rw [hs,sub_zero,Int.natAbs_mul,Int.natAbs_natCast]
  rw [← Int.natCast_natAbs] at hn
  have : 48 < z.natAbs := by omega
  unfold unit;omega

theorem trap_tape (f : Factors) (h : IntegerTable.Valid (trapParams f)) {z : ℤ}
    {tape : List Bool} (hz : FiniteSampler.sample (table (trapParams f) h) tape = some z) :
    |z| ≤ 48 := trap_bound f h (hz ▸ tape_retry _ 128 tape)

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
