import PE.ExpLUT.Practical.PackedSampler.Base
import PE.ExpLUT.Practical.PackedRing.Anchor

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

open PackedRing (zeroPlace onePlace putLift)
variable {v : Compact.R calendar} {q : Tower calendar} {j : Fin calendar.n} {D : Draws calendar}

/-- The two reachable initialization calls, followed by both return guards.
A rejected first draw has no second call. -/
def PairReady (v : Compact.R calendar) (q : Tower calendar) (j : Coeff) (D : Draws calendar) :=
  (0 ≤ canonical v q j ∧ canonical v q j < ↑(calendar.qPrimes.get q)) ∧
  initPass (liftWord v q j) (widthWord calendarBytes (q,j,zeroPlace)) weightWords ∧
  ∀ t, Drew calendar_geometry v (q,j,zeroPlace) D t →
    let Dt := GPV.write (q,j,zeroPlace) D t
    let h := startWord v q j t
    initPass (digitWord h onePlace) (widthWord calendarBytes (q,j,onePlace)) weightWords ∧
    ∀ a, Drew calendar_geometry v (q,j,onePlace) Dt a →
      Returned (updateWord h onePlace a) v q j zeroPlace (putLift D q j t a) ∧
      finishDigit v (putLift D q j t a) q onePlace j=a

theorem pair_ready (hs : Start D q j) (v : Compact.R calendar) : PairReady v q j D := by
  have hq := PackedRing.limits (PackedRing.q_valid (List.get_mem calendar.qPrimes q))
  let : NeZero (calendar.qPrimes.get q) := ⟨by omega⟩
  obtain ⟨h,h'⟩ := calendar_sampleG v q j D hs
  refine ⟨?_,h.init,?_⟩
  · unfold canonical;exact ⟨by positivity,by exact_mod_cast (ZMod.val_lt _)⟩
  intro t ht
  obtain ⟨hd,ha⟩ := (h' t ht).2
  refine ⟨hd.init,?_⟩
  intro a hu
  refine ⟨(ha a hu).2,?_⟩
  have hj : onePlace.val ≠ 0 := by decide
  change finishDigit v (putLift D q j t a) q onePlace j=a
  erw [putLift,finishDigit,same_digit hj,ite_eq_right hj,add_zero]

/-- Retry codes of the two-call primitive. The sentinel 3 is the
initial retry value and survives an arithmetic failure. -/
def pairCode (range liftOK liftHit digitOK digitHit returned : Bool) : ℕ :=
  if !(range && liftOK) then 3 else if !liftHit then 1 else
  if !digitOK then 3 else if !digitHit then 2 else if returned then 0 else 3

theorem retry_codes (l d z : Bool) :
    pairCode true true false l d z=1 ∧ pairCode true true true true false z=2 ∧
    pairCode true true true true true true=0 := by decide +revert

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler
