import PE.ExpLUT.Practical.Correctness.Files
import PE.ExpLUT.Practical.CircuitUniformInstances

/-! One contract for the decoded machines and all physical replays, independent of authorization and abort. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
open SigabaNeo Cslib Cslib.Probability SigabaNeo.Lattices Compact PreimageSampling
open FinitePE BlockSampler CoinLoader ExpLUTSaved.Uniform
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
variable {p : Params}

noncomputable section
variable {file : Files} {C : Core p} (H : Fits p)

structure Contract (H : Fits p) (file : Files) (C : Core p) : Prop where
  stages : Implements file C
  valid : ∀ F x b, (wiring H F x b).Valid C
  verified : Verified H C

namespace Contract
variable {H} (h : Contract H file C) (F : FinitePE.BP p) (x : Attr p) (b : Bool)
include h

theorem law :
    joint file (wiring H F x b) = C.tmJoint (wiring H F x b) :=
  joint_exact h.stages _ (h.valid F x b)

theorem fixed (t ps pk pe pd : List Bool) (ht : t.length=C.tapeLength)
    (hs : ps.length=padding file .setup) (hk : pk.length=padding file .keyGen)
    (he : pe.length=padding file .enc) (hd : pd.length=padding file .dec) :
    replay file (wiring H F x b) t ps pk pe pd =
      pure (true,C.transcript (wiring H F x b) t) :=
  replay_exact h.stages _ (h.valid F x b) t ps pk pe pd ht hs hk he hd

theorem answer (ha : F.result x=0) (t : List Bool) :
    Verdict b (C.transcript (wiring H F x b) t) :=
  (h.verified F x b ha).1 t

theorem no_wrong (ha : F.result x=0) :
    (joint file (wiring H F x b)).toOuterMeasure (Wrong b) = 0 := by
  rw [h.law F x b]
  exact (h.verified F x b ha).2.2
end Contract

theorem contracted {f : Factors} (body : KeyBody p f) (margin : Safe p)
    (h : Implements file (protocol H body)) :
    Contract H file (protocol H body) :=
  ⟨h,valid H body,verify H body margin⟩

variable {P : SpectralSampler.Profile p} (z : Initialized P factors)

theorem scheduled (s : ExpLUTSaved.Uniform.Schedule) (margin : Safe p)
    (h : Implements file (Tables.wanted H z s)) :
    Contract H file (Tables.wanted H z s) := by
  let D := generated P factors z
  cases s with
  | classical v => exact contracted H (original H P (fun i => v[i]) D) margin h
  | indexed a n => exact contracted H (indexed H P D a n) margin h
  | retry a r => exact contracted H (retried H P D a r) margin h

#print axioms Contract.fixed
#print axioms Contract.law
#print axioms Contract.no_wrong
#print axioms scheduled

end

end AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
