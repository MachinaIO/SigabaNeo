import PE.ExpLUT.Practical.CircuitFast.Script
import PE.ExpLUT.Practical.CircuitFast.GuardFamily

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {d : ℕ}
open CoinLoader.Gates Reliability BlockSampler
namespace Script
variable {m u : ℕ} {p : Params} {R : Run p}
def Listing (h : FinitePE.Fits p) (m u : ℕ) (R : Run p) :=
  ∃ b : Recipe.Body (m+(input h).bits+1+work h u),
    b.steps.length ≤ work h u ∧ b.outputs.length = (keyCode h).bits ∧
    ∃ C : Circuit (stage h m R), HEq C.gates (build m (input h).bits (work h u) b) ∧
      Outcomes h m u R C

theorem generate (h : FinitePE.Fits p) (l : Body m u R) : Listing h m u R := by
  let run (t : Frame m (input h).bits) := ((input h).get t.2.val).bind
    fun a => R a.2 a.1.1 a.1.2 t.1.val
  have a : Build (initial m (input h).bits) (work h u) (Encoded (keyCode h)) run := by
    unfold run
    apply Build.bind (parse (DecNet.keyInput h)) (se _)
    intro D e x v
    have b : Bits D m (fun t => t.1.val) :=
      ⟨fun t => t.1.property,fun i hi => Or.inl (e (coins ⟨_,⟨i,hi,rfl⟩,rfl⟩))⟩
    obtain ⟨_,s,y,z,w,g⟩ := l v.1.1 v.1.2 v.2 b
    exact ⟨_,s,y,z,((parseq h).vec _).out w,g⟩
  obtain ⟨b,ll,j,e⟩ := assemble (run:=run) a
  let gs := build m (input h).bits (work h u) b
  have ok (x t : List Bool) (ht : t.length = m) : eval x gs t = (stage h m R).eval x t :=
    e (⟨t,ht⟩,⟨x⟩)
  let C : Circuit (stage h m R) := ⟨_,gs,fun x t _ ht => ok x t ht⟩
  have len : C.gates.length ≤ gates (input h).bits (work h u) (keyCode h).bits :=
    size b ll j
  refine ⟨b,ll,j,C,HEq.rfl,outcomes ⟨rfl,len,(cost_le C).trans ?_,ok⟩⟩
  unfold charge costBound stateBound bound
  dsimp only
  gcongr <;> exact le_rfl

theorem radixListing {P : Profile p} {f : BlockSampler.Factors} (h : FinitePE.Fits p)
    (z : Initialized P f) (d : ℕ) (rt : Roots P) (a : Extension.Profile) (r extra : ℕ) :
    Listing h (bitsNeeded p r extra) (keyCost p (publicWidth P) d a r extra)
      (runKey d z a r extra) := by
  obtain ⟨l,w⟩ := publicWidths h z rt
  exact generate h (fastBody h l w z d a r extra)

theorem guarded {g : Trap p → Bool} {v : ℕ} (h : FinitePE.Fits p)
    (a : Guard.BitPlan g v) (b : Body m u R) :
    Listing h m (v+u+1) (Guard.guarded g R) :=
  generate h (Guard.beforeBody h a b)

theorem guardedListing :
    ∃ v, Guard.BitPlan Guard.allow v ∧ ∀ (a : Extension.Profile) (r extra : ℕ),
      Listing calendar_fits (bitsNeeded calendar r extra)
        (v+keyCost calendar (publicWidth calendarProfile) 14 a r extra+1)
        (Guard.guarded Guard.allow (runKey 14 calendarInitialized a r extra)) := by
  obtain ⟨v,g⟩ := Guard.calendarNet
  refine ⟨v,g,?_⟩
  intro a r extra
  obtain ⟨l,w⟩ := publicWidths calendar_fits calendarInitialized calendarRoots
  exact guarded (g:=Guard.allow) calendar_fits g
    (fastBody calendar_fits l w calendarInitialized 14 a r extra)

end Script

end
end ExpLUTSaved.KeyNet.Fast
