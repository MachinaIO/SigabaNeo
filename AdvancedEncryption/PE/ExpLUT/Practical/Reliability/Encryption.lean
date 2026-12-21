import PE.ExpLUT.Practical.Reliability.Setup
import PE.ExpLUT.Practical.Reliability.Fresh
import PE.ExpLUT.Practical.CircuitEncDraw

/-! The actual encryption pipeline succeeds exactly on the intersection of
the ternary and fresh-noise events, on every tape and for every public key. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open ExpLUTSaved

def noiseSlots (p : Params) :=
  if p.sigmaChi = 0 then 0 else EncNet.groupCount p * p.n

def secretOK (p : Params) := SlotsGood (available 1) 0 p.n ub

def errorsOK (p : Params) :=
  SlotsGood (within p.errorCutoff) (p.n*ub) (noiseSlots p) db

theorem enc_layout (p : Params) : encBits p = p.n*ub + noiseSlots p * db := by
  unfold encBits noiseSlots EncNet.groupCount
  split <;> simp

theorem secret_iff (w : Tape) (a : ℕ) :
    (∃ z, bounded w a 3 = some z) ↔ available 1 (slot w a ub) := by
  refine ⟨?_,bounded_some (by decide)⟩
  rintro ⟨z,hz⟩ h
  obtain ⟨i,hi,eq⟩ := List.exists_of_findSome?_eq_some hz
  have lt := List.mem_range.mp hi
  have hu := (allLow_iff 1 128 _).mp h i lt
  rw [subslot w a ub (64*i) 64 (by unfold ub; omega)] at hu
  dsimp only at eq
  rw [ite_eq_left (show ofMSB (slot w (a+64*i) 64) < 2^64 % 3 from hu)] at eq
  cases eq

variable {w : Tape}

theorem fresh_necessary {n q a k : ℕ} {z : Poly n q}
    (h : noisePoly factors n q chi (some k) w a = some z) (i : Fin n) :
    within k (slot w (a+i.val*db) db) := by
  rw [noisePoly, ite_eq_right (by norm_num [chi] : chi ≠ 0)] at h
  obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp (GeneratedKey.gather_at _ h i)
  change gaussian (normal chi) _ _ = some v at hv
  rw [fresh_read] at hv
  unfold within
  rw [Option.some.inj hv]
  by_contra! hh
  simp [hh] at he

theorem noise_ok (hs : p.sigmaChi = 0 ∨ p.sigmaChi = chi) (ok : errorsOK p w)
    (q i : ℕ) (hi : i < EncNet.groupCount p) :
    ∃ z, noisePoly factors p.n q p.sigmaChi (some p.errorCutoff) w
      (p.n*ub+i*p.n*db) = some z := by
  rcases hs with hs|hs
  · simp [hs, noisePoly]
  rw [hs]
  apply fresh_some
  intro j
  have ij : i*p.n+j.val < noiseSlots p := by
    rw [noiseSlots, hs, ite_eq_right (by norm_num [chi] : chi ≠ 0)]
    exact flat hi j.isLt
  have h := ok ⟨_,ij⟩
  change within p.errorCutoff (slot w (p.n*ub+(i*p.n+j.val)*db) db) at h
  rw [Nat.add_mul, ← Nat.add_assoc] at h
  exact h

variable (x : Attr p) (b : Bool) (K : PK p)

theorem enc_some (hs : p.sigmaChi = 0 ∨ p.sigmaChi = chi)
    (s : secretOK p w) (e : errorsOK p w) :
    ∃ c, enc factors x b K w = some c := by
  unfold enc
  have good := noise_ok hs e
  refine bind_some (gather_some _ fun i => bind_some ((secret_iff w _).mpr ?_)
    (fun _ => ⟨_,rfl⟩)) ?_
  · simpa only [zero_add] using s i
  intro secret
  dsimp only
  refine bind_some (gather_some _ fun i => good _ _ (by unfold EncNet.groupCount; omega)) ?_
  intro A
  refine bind_some (good _ _ (by unfold EncNet.groupCount; omega)) ?_
  intro msg
  refine bind_some (gather_some _ fun i => good _ _ (by unfold EncNet.groupCount; omega)) ?_
  intro init
  refine bind_some (gather_some _ fun i => good _ _ (by unfold EncNet.groupCount; omega)) ?_
  intro aux
  refine bind_some (gather_some _ fun i => good _ _ (by unfold EncNet.groupCount; omega)) ?_
  intro top
  refine bind_some (gather_some _ fun i => good _ _ (by unfold EncNet.groupCount; omega))
    (fun _ => ⟨_,rfl⟩)

/-- Consecutive polynomial groups including the singleton message. -/
theorem cover {P : ℕ → Prop} (h₁ : ∀ i : Fin p.mB, P i.val) (h₂ : P p.mB)
    (h₃ : ∀ i : Fin (m p), P (p.mB+1+i.val))
    (h₄ : ∀ i : Fin (helpers p), P (p.mB+1+m p+i.val))
    (h₅ : ∀ i : Fin (p.ell*m p), P (p.mB+1+m p+helpers p+i.val))
    (h₆ : ∀ i : Fin (companions p), P (p.mB+1+m p+helpers p+p.ell*m p+i.val))
    (j : ℕ) (hj : j < EncNet.groupCount p) : P j := by
  unfold EncNet.groupCount at hj
  by_cases l₁ : j < p.mB
  · exact h₁ ⟨j,l₁⟩
  by_cases l₂ : j = p.mB
  · exact l₂.symm ▸ h₂
  by_cases l₃ : j < p.mB+1+m p
  · simpa only [Nat.add_sub_of_le (show p.mB+1 ≤ j by omega)] using
      h₃ ⟨j-(p.mB+1),by omega⟩
  by_cases l₄ : j < p.mB+1+m p+helpers p
  · simpa only [Nat.add_sub_of_le (le_of_not_gt l₃)] using
      h₄ ⟨j-(p.mB+1+m p),by omega⟩
  by_cases l₅ : j < p.mB+1+m p+helpers p+p.ell*m p
  · simpa only [Nat.add_sub_of_le (le_of_not_gt l₄)] using
      h₅ ⟨j-(p.mB+1+m p+helpers p),by omega⟩
  simpa only [Nat.add_sub_of_le (le_of_not_gt l₅)] using
    h₆ ⟨j-(p.mB+1+m p+helpers p+p.ell*m p),by omega⟩

theorem enc_necessary (hs : p.sigmaChi = 0 ∨ p.sigmaChi = chi)
    {c : CT p} (h : enc factors x b K w = some c) :
    secretOK p w ∧ errorsOK p w := by
  unfold enc at h
  obtain ⟨s,hsec,h⟩ := Option.bind_eq_some_iff.mp h
  constructor
  · intro i
    rw [zero_add, ← secret_iff]
    obtain ⟨u,hu,_⟩ := Option.bind_eq_some_iff.mp (GeneratedKey.gather_at _ hsec i)
    exact ⟨u,hu⟩
  obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨msg,hm,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨init,hi,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨aux,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨top,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cmp,hc,_⟩ := Option.bind_eq_some_iff.mp h
  rintro ⟨i,hlt⟩
  change within p.errorCutoff (slot w (p.n*ub+i*db) db)
  unfold noiseSlots at hlt
  rcases hs with hs|hs
  · rw [ite_eq_left hs] at hlt
    omega
  rw [ite_eq_right (by rw [hs]; norm_num [chi])] at hlt
  have hn : 0 < p.n := Nat.pos_of_ne_zero (fun hn => by rw [hn,mul_zero] at hlt; omega)
  have hz : i / p.n < EncNet.groupCount p := (Nat.div_lt_iff_lt_mul hn).mpr hlt
  let j : Fin p.n := ⟨i % p.n,Nat.mod_lt _ hn⟩
  have hv : i = i / p.n * p.n + j.val :=
    ((add_comm _ _).trans (Nat.mod_add_div' i p.n)).symm
  have cell (g q : ℕ) {z : Poly p.n q}
      (hg : noisePoly factors p.n q p.sigmaChi (some p.errorCutoff) w
        (p.n*ub+g*p.n*db) = some z) :
      within p.errorCutoff (slot w (p.n*ub+g*p.n*db+j.val*db) db) := by
    rw [hs] at hg
    exact fresh_necessary hg j
  rw [hv, Nat.add_mul, ← Nat.add_assoc]
  refine cover (p := p) (P := fun g =>
    within p.errorCutoff (slot w (p.n*ub+g*p.n*db+j.val*db) db))
    (fun a => cell _ _ (GeneratedKey.gather_at _ hA a)) (cell _ _ hm)
    (fun a => cell _ _ (GeneratedKey.gather_at _ hi a))
    (fun a => cell _ _ (GeneratedKey.gather_at _ ha a))
    (fun a => cell _ _ (GeneratedKey.gather_at _ ht a))
    (fun a => cell _ _ (GeneratedKey.gather_at _ hc a)) _ hz

theorem enc_iff (hs : p.sigmaChi = 0 ∨ p.sigmaChi = chi) (w : Tape) :
    (enc factors x b K w ≠ none) ↔ secretOK p w ∧ errorsOK p w := by
  rw [← Option.isSome_iff_ne_none, Option.isSome_iff_exists]
  exact ⟨fun ⟨_,h⟩ => enc_necessary x b K hs h, fun h => enc_some x b K hs h.1 h.2⟩

#print axioms enc_some
#print axioms enc_necessary
#print axioms enc_iff
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
