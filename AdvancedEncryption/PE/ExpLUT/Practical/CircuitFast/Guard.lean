import PE.ExpLUT.Practical.CircuitFast.Test

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {d : ℕ}
namespace Guard
open Source Source.ExactCap
variable {p : Params}

open CoinLoader.Gates Reliability BlockSampler
variable {m u v : ℕ} {R : Run p} {g : Trap p → Bool}

def guarded (g : Trap p → Bool) (R : Run p) : Run p :=
  fun F K T w => if g T then R F K T w else none

theorem beforeBody (h : FinitePE.Fits p) (a : BitPlan g v) (b : Body m u R) :
    Body m (v+u+1) (guarded g R) := by
  intro S G K T F c pk tr bp tape
  obtain ⟨_,q,test⟩ := a tr
  obtain ⟨_,l,ok,y,w,e⟩ := b (K:=K) (T:=T) (F:=F)
    ((publicParser h).stable q.sub pk) (trapStable q.sub tr) ((DecNet.bpParser h).stable q.sub bp) (tape.up q.sub)
  obtain ⟨_,r,z⟩ := gate (test.up l) ok (· && ·)
  refine ⟨_,(q.seq l).seq r,?_,y,sKey r.sub w,?_⟩
  · convert z using 1
    funext t
    simp only [guarded]
    cases g (T t) <;> simp
  intro t ht
  simp only [guarded] at ht ⊢
  split at ht
  · rename_i hh
    rw [ite_eq_left hh]
    exact e t ht
  · simp at ht

/-- Reject before the body. Boolean gates run on a fixed schedule, even
when the status wire suppresses the eventual output. -/
theorem compileGuard (h : FinitePE.Fits p) (l : BitPlan g v) (b : Body m u R) :
    ∃ C, Size h m (v+u+1) (guarded g R) C ∧
      Complete (stage h m (guarded g R)) (work h (v+u+1)) C := by
  obtain ⟨C,ok⟩ := realize h (beforeBody h l b)
  exact ⟨C,ok,complete ok⟩

def allow (t : Trap calendar) := calendarTest (Source.centered t)
theorem allow_iff (t : Trap calendar) : allow t = true ↔ Admitted calendarProfile t 21000 :=
  ExactCap.calendar_iff t

theorem calendarGuard :
    ∃ v, BitPlan allow v ∧ ∀ (a : Extension.Profile) (r extra : ℕ),
      let m := bitsNeeded calendar r extra
      let u := v+keyCost calendar (publicWidth calendarProfile) 14 a r extra+1
      let R := guarded allow (runKey 14 calendarInitialized a r extra)
      ∃ C, Size calendar_fits m u R C ∧ Complete (stage calendar_fits m R) (work calendar_fits u) C := by
  obtain ⟨v,l⟩ := calendarNet
  refine ⟨v,l,?_⟩
  intro a r extra
  obtain ⟨x,y⟩ := publicWidths calendar_fits calendarInitialized calendarRoots
  exact compileGuard calendar_fits l (fastBody calendar_fits x y calendarInitialized 14 a r extra)

end Guard

end
end ExpLUTSaved.KeyNet.Fast
