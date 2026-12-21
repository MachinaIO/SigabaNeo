import VerifiedGate.Dispatch
import PE.ExpLUT.Practical.Reliability.ConcreteJoint

/-! Concrete, cost-bounded program images for all runtime inputs and all eight cores. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.FinitePE
open AdvancedEncryption.ExpLUT.Practical.Correctness
open AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {p : Params} (H : Fits p) (C : Core p)

def Miss (b : Bool) : Option _root_.ExpLUT.Transcript → Prop
  | none => True
  | some z => z.dec ≠ [b]

/-- The output law refers to the unique result of the Lachesis pipeline
on every tape. A missing schedule counts as a failure in the last clause. -/
structure Corresponds (G : Correctness.Gates C) (w : Core.Wiring) : Prop where
  calls : C.Refines (device G) w (Equiv.refl _)
  realizes : ∀ a (t : List Bool), t.length = C.tapeLength → ∀ z,
    pipeline (executeAt a) (bundle G) w.inputs (C.coins t) z ↔
      z = Core.record (C.transcript w t)
  replay : ∀ t ps pk pe pd : List Bool, t.length = C.tapeLength →
    ps.length = C.setup.coinCount + 2 + G.machines.setup.time →
    pk.length = C.keyGen.coinCount + 2 + G.machines.keyGen.time →
    pe.length = C.enc.coinCount + 2 + G.machines.enc.time →
    pd.length = C.dec.coinCount + 2 + G.machines.dec.time →
    (fun z => if z.1 then some (Core.record z.2) else none) <$>
      G.machines.replay w t ps pk pe pd =
      pure (_root_.ExpLUT.execute (device G) w.inputs (C.coins t))
  compiled : C.gpuJoint (device G) w = (G.machines.joint w).map (some ∘ Core.record)
  reference : C.gpuJoint (device G) w = (C.tmJoint w).map (some ∘ Core.record)
  failure : ∀ b, chance (C.gpuJoint (device G) w) (Miss b) =
    chance (C.tmJoint w) (fun y => y.2.2.2 ≠ [b])

theorem correspondence (G : Correctness.Gates C) (w : Core.Wiring) (hw : w.Valid C) :
    Corresponds C G w := by
  obtain ⟨hc,hr⟩ := exact_joint G w hw
  refine ⟨refines G w hw,exact_execution G w hw,exact_replay G w hw,hc,hr,?_⟩
  intro b
  rw [hr,chance_map]
  rfl

def MatchesAll (d : ℝ) :=
  ∃ (u : ℕ) (G : Correctness.Gates C), cost G.machines ≤ cap H C factors u ∧
    ∀ (F : FinitePE.BP p) (x : Attr p) (b : Bool),
      let w := wiring H F x b
      Corresponds C G w ∧ (F.result x = 0 →
        (∀ a (t : List Bool), t.length = C.tapeLength → ∀ z,
          pipeline (executeAt a) (bundle G) w.inputs (C.coins t) z →
          Verdict b (z.setup,z.keyGen,z.enc,z.dec)) ∧
        chance (C.gpuJoint (device G) w) (Miss b) ≤ ENNReal.ofReal d)

theorem certify_core (built : Built H C) (verified : Verified H C)
    (body : KeyBody p factors) (he : C = Correctness.protocol H body)
    (d : ℝ) (bound : ∀ (F : FinitePE.BP p) (x : Attr p) (b : Bool), F.result x = 0 →
      failed H F x b C ≤ ENNReal.ofReal d) : MatchesAll H C d := by
  obtain ⟨u,G,_,hc,_⟩ := built
  refine ⟨u,G,hc,?_⟩
  intro F x b
  have hw : (wiring H F x b).Valid C := he.symm ▸ Correctness.valid H body F x b
  have h := correspondence C G _ hw
  refine ⟨h,?_⟩
  intro auth
  constructor
  · intro a t ht z hz
    rw [(h.realizes a t ht z).mp hz]
    exact (verified F x b auth).1 t
  · rw [h.failure]
    exact bound F x b auth

theorem small_correct :
    MatchesAll small_fits smallPE (1/62000) ∧
    MatchesAll small_fits ColumnRetry.small23 (1202/10^14) :=
  ⟨certify_core _ _ small_machines.1 small_verified.1 _ (core_as_original _ _ _) _
      fun F x b h => (small_closed F x b h).1,
    certify_core _ _ small_machines.2 small_verified.2 _ (core_as_retried _ _ _ _ _) _
      fun F x b h => (small_closed F x b h).2⟩

theorem noisy_correct :
    MatchesAll noisy_fits noisyPE (1/62000) ∧
    MatchesAll noisy_fits ColumnRetry.noisy23 (126/10^13) :=
  ⟨certify_core _ _ noisy_machines.1 noisy_verified.1 _ (core_as_original _ _ _) _
      fun F x b h => (noisy_closed F x b h).1,
    certify_core _ _ noisy_machines.2 noisy_verified.2 _ (core_as_retried _ _ _ _ _) _
      fun F x b h => (noisy_closed F x b h).2.2⟩

theorem calendar_correct :
    MatchesAll calendar_fits calendarPE 1 ∧
    MatchesAll calendar_fits Extension.calendarFivePE (977/1000) ∧
    MatchesAll calendar_fits ColumnRetry.calendar23 (4391/10^18) ∧
    MatchesAll calendar_fits ColumnRetry.calendar64 (4391/10^18) :=
  ⟨certify_core _ _ calendar_machines.1 calendar_verified.1 _ (core_as_original _ _ _) _
      fun F x b _ => by rw [ENNReal.ofReal_one]; exact chance_le _ _,
    certify_core _ _ calendar_machines.2.1 calendar_verified.2.1 _ (core_as_indexed _ _ _ _ _) _
      fun F x b h => (calendar_closed F x b h).2.1,
    certify_core _ _ calendar_machines.2.2.1 calendar_verified.2.2.1 _ (core_as_retried _ _ _ _ _) _
      fun F x b h => (calendar_closed F x b h).2.2.1,
    certify_core _ _ calendar_machines.2.2.2 calendar_verified.2.2.2 _ (core_as_retried _ _ _ _ _) _
      fun F x b h => (calendar_closed F x b h).2.2.2⟩

#print axioms small_correct
#print axioms noisy_correct
#print axioms calendar_correct
end

end VerifiedGate
