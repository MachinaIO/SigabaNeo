import PE.ExpLUT.Practical.PackedSampler.Transfer

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- This models job status after the CDT primitive. A finite
rejection/exhaustion is handled separately from an arithmetic error. -/
def roundStatus (x : Q) (accepted : Bool) : ℕ := by
  classical
  exact if initPass x (loadQ calendarBytes.rounding) weightWords then
    if accepted then 0 else 1
  else 2

theorem round_status {x : Q} (h : initPass x (loadQ calendarBytes.rounding) weightWords)
    (hit : Bool) : roundStatus x hit = (if hit then 0 else 1) := by
  simp [roundStatus,h]

open PackedRing (actual zeroPlace onePlace putLift)
variable {q : Tower calendar} {j : Fin calendar.n} {D : Draws calendar}
variable {v : Compact.R calendar}

/-- A sampleG invocation is either stopped at a rejected call or
reaches both accepted draws. This relation imposes no constraint
on an unread second triple. -/
def ReachedPair (v : Compact.R calendar) (q : Tower calendar) (j : Fin calendar.n)
    (D : Draws calendar) (t a : Option ℤ) : Prop :=
  ∀ u, t=some u → Drew calendar_geometry v (q,j,zeroPlace) D u ∧
    ∀ z, a=some z → Drew calendar_geometry v (q,j,onePlace) (GPV.write (q,j,zeroPlace) D u) z

def checkPair (v : Compact.R calendar) (q : Tower calendar) (j : Fin calendar.n)
    (t a : Option ℤ) : ℕ := by
  classical
  exact if canonical v q j < ↑(calendar.qPrimes.get q) ∧
      initPass (liftWord v q j) (widthWord calendarBytes (q,j,zeroPlace)) weightWords then
    match t with
    | none => 1
    | some u =>
      let h := startWord v q j u
      if initPass (digitWord h onePlace) (widthWord calendarBytes (q,j,onePlace)) weightWords then
        match a with
        | none => 2
        | some z =>
          let x := updateWord h onePlace z
          if ¬x.bad ∧ x.mag.hi.val < 2^63 then 0 else 3
      else 3
    else 3

theorem pair_status {t a : Option ℤ} (hs : Start D q j) (h : ReachedPair v q j D t a) :
    checkPair v q j t a = if t.isSome then if a.isSome then 0 else 2 else 1 := by
  obtain ⟨hr,hi,hx⟩ := pair_ready hs v
  unfold checkPair
  rw [ite_eq_left ⟨hr.2,hi⟩]
  cases t with
  | none => rfl
  | some u =>
    obtain ⟨hu,ha⟩ := h u rfl
    obtain ⟨hd,hr⟩ := hx u hu
    dsimp only
    rw [ite_eq_left hd]
    cases a with
    | none => rfl
    | some z =>
      have he := (hr z (ha z rfl)).1
      dsimp only
      rw [ite_eq_left ⟨he.1,he.2.1⟩];rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
