import PE.ExpLUT.Practical.Reliability.Closed

/-! Optional independent whole-protocol restarts. Each trial consumes the full logical allocation. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open Correctness

namespace Restart

/-- Retain all four output words, including the key and master, or discard
the entire attempt on an upstream abort. The decision is independent of the
message and does not consult the decoded value. -/
def keep (z : Core.Transcript) : Option Core.Transcript :=
  if z.1 = [] ∨ z.2.1 = [] ∨ z.2.2.1 = [] then none else some z

theorem keep_none (z : Core.Transcript) : keep z = none ↔ Aborted z := by
  unfold keep Aborted
  split
  · rename_i h
    exact ⟨fun _ => h,fun _ => rfl⟩
  · rename_i h
    exact ⟨(fun e => nomatch e),fun e => (h e).elim⟩

theorem keep_some (t z : Core.Transcript) : keep t = some z ↔ t = z ∧ ¬Aborted z := by
  unfold keep Aborted
  split
  · rename_i h
    exact ⟨(fun e => nomatch e),fun ⟨he,hn⟩ => (hn (he ▸ h)).elim⟩
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => ⟨he,he ▸ h⟩,And.left⟩

variable (C : Core p) (w : Core.Wiring)

def attempt (bits : BitString C.tapeLength) := keep (C.transcript w (List.ofFn bits))

def run (r : ℕ) := Extension.layer (attempt C w) r

def law (r : ℕ) :=
  (PMF.uniformOfFintype (BitString (r*C.tapeLength))).map (run C w r)

def trial := (C.tmJoint w).map keep

theorem fair (hw : w.Valid C) (r : ℕ) :
    law C w r = Extension.retry (trial C w) r := by
  rw [law,run,Extension.block_law.2.1,trial,C.tmJoint_tape w hw,
    BitString.uniformList,PMF.map_comp,PMF.map_comp]
  rfl

theorem masses (hw : w.Valid C) (r : ℕ) :
    law C w r none = trial C w none ^ r ∧
    ∀ y, law C w r (some y) = Extension.scale (trial C w) r * trial C w (some y) := by
  rw [fair C w hw]
  exact Extension.retry_mass _ _

theorem conditional (hw : w.Valid C) (r : ℕ) (s : Set (Option Core.Transcript))
    (hs : none ∉ s) (hv : ∃ z ∈ s, z ∈ (trial C w).support) :
    ∃ hu, (law C w (r+1)).filter s hu = (trial C w).filter s hv := by
  let q := trial C w
  refine Extension.scaled_filter _ _ s (Extension.scale q (r+1)) ⟨?_,?_⟩ ?_ hv
  · simpa [Extension.scale] using Finset.single_le_sum (f := fun j => q none ^ j)
      (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.succ_pos r))
  · exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.pow_ne_top (PMF.apply_ne_top q none)
  · rintro (_|y) hy
    · exact (hs hy).elim
    · exact (masses C w hw _).2 y

theorem returned (hw : w.Valid C) (r : ℕ) {z : Core.Transcript}
    (h : some z ∈ (law C w r).support) :
    z ∈ (C.tmJoint w).support ∧ ¬Aborted z := by
  have hq : some z ∈ (trial C w).support := by
    rw [PMF.mem_support_iff] at *
    rw [(masses C w hw _).2] at h
    exact right_ne_zero_of_mul h
  rw [trial, PMF.mem_support_map_iff] at hq
  obtain ⟨y,hy,hk⟩ := hq
  obtain ⟨rfl,hz⟩ := (keep_some _ _).mp hk
  exact ⟨hy,hz⟩

variable {w} (H : Fits p) (F : FinitePE.BP p) (x : Attr p) (b : Bool)

theorem discarded (hv : Verified H C) (auth : F.result x = 0) :
    trial C (wiring H F x b) none = failed H F x b C := by
  rw [trial,← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply,failed,chance]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext y
  change (keep y = none ∧ _) ↔ (y.2.2.2 ≠ [b] ∧ _)
  rw [keep_none]
  apply and_congr_left
  intro hy
  exact (((hv F x b auth).2.1 y hy).2.not.trans not_not).symm

def Guarantee (H : Fits p) (C : Core p) (r : ℕ) : Prop :=
  ∀ (F : FinitePE.BP p) (x : Attr p) (b : Bool), F.result x = 0 →
    let q := law C (wiring H F x b) r
    q none = failed H F x b C ^ r ∧ q none ≤ ENNReal.ofReal (1/2^128) ∧
    ∀ z, some z ∈ q.support → z.2.2.2 = [b]

theorem amplify (hv : Verified H C) (body : KeyBody p factors)
    (he : C = protocol H body) (r : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (ht : d^r ≤ 1/2^128)
    (bound : ∀ (F : FinitePE.BP p) (x : Attr p) (b : Bool), F.result x = 0 →
      failed H F x b C ≤ ENNReal.ofReal d) : Guarantee H C r := by
  intro F x b auth
  have hw : (wiring H F x b).Valid C := he.symm ▸ Correctness.valid H body F x b
  have hm := (masses C _ hw r).1.trans (congrArg (· ^ r) (discarded C H F x b hv auth))
  refine ⟨hm,hm.trans_le ?_,?_⟩
  · apply (pow_le_pow_left₀ zero_le (bound F x b auth) r).trans
    rw [← ENNReal.ofReal_pow hd]
    exact ENNReal.ofReal_le_ofReal ht
  · intro z hz
    have h := returned C _ hw r hz
    exact ((hv F x b auth).2.1 z h.1).2.mpr h.2

theorem guarantees :
    Guarantee small_fits ColumnRetry.small23 4 ∧
    Guarantee noisy_fits ColumnRetry.noisy23 4 ∧
    Guarantee calendar_fits ColumnRetry.calendar23 3 ∧
    Guarantee calendar_fits ColumnRetry.calendar64 3 :=
  ⟨amplify _ _ small_verified.2 _ (core_as_retried _ _ _ _ _) 4 (1202/10^14)
      (by norm_num) (by norm_num) fun F x b h => (small_closed F x b h).2,
   amplify _ _ noisy_verified.2 _ (core_as_retried _ _ _ _ _) 4 (126/10^13)
      (by norm_num) (by norm_num) fun F x b h => (noisy_closed F x b h).2.2,
   amplify _ _ calendar_verified.2.2.1 _ (core_as_retried _ _ _ _ _) 3 (4391/10^18)
      (by norm_num) (by norm_num) fun F x b h => (calendar_closed F x b h).2.2.1,
   amplify _ _ calendar_verified.2.2.2 _ (core_as_retried _ _ _ _ _) 3 (4391/10^18)
      (by norm_num) (by norm_num) fun F x b h => (calendar_closed F x b h).2.2.2⟩

#print axioms fair
#print axioms conditional
#print axioms guarantees

end Restart
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
