import VerifiedGate.Radix
import PE.ExpLUT.Practical.Reliability.CalendarFixtureReplay
import PE.ExpLUT.Practical.Reliability.CalendarChannelResult

/-! Connect the actual gate PTX file to the packed calendar source model for the identical three byte arrays. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.FinitePE
open AdvancedEncryption.ExpLUT.Practical.Correctness
open AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace Radix
open CalendarTape
set_option maxRecDepth 3200
variable {r : Nat} {g : Bool} (G : Correctness.Gates (select g r))
  (x : Attr calendar) (b : Bool) (loc : Address)

def onBytes (z : Call.Buffers r) (out : Option _root_.ExpLUT.Transcript) :=
  Entropy.process (fromText source loc) (Entropy.budget (select g r)) (bundle G)
    (wiring calendar_fits Block.date x b).inputs (Indexed.image z.s z.k z.e) out

theorem transcript (z : Call.Buffers r) (out : Option _root_.ExpLUT.Transcript) :
    onBytes G x b loc z out ↔ out = some (Core.record ((select g r).transcript
      (wiring calendar_fits Block.date x b) (Call.input z))) :=
  Indexed.same_execution (reservations g r) G _ _ _ _
    (valid g r Block.date x b) loc out

/-- Any callback, including strided access and any invocation numbers.
The template with the guard installed also covers out-of-domain Setup. -/
theorem channel (s : Bus.Channel r → CalendarTape.Device.Plan) (h : Bus.Channel r)
    (hg : g = true ∨ ¬Call.excluded h.view) (out : Option _root_.ExpLUT.Transcript) :
    onBytes G x b loc h.view out ↔
      out = some (Core.record (Bus.Channel.observe s g x b h)) := by
  rw [transcript]
  cases g
  · rw [Bus.Channel.original s x b h (hg.resolve_left (by decide))]
    rfl
  · rw [Bus.Channel.pointwise]
    rfl

/-- On-device generation in regression mode. Compare all four outputs,
including aborts, with the gate pipeline reading the callback bytes. -/
theorem generated (s : CalendarTape.Device.Plan) (ids : Bus.Ids)
    (hg : g = true ∨ ¬Call.excluded (Fixture.service r ids).view)
    (out : Option _root_.ExpLUT.Transcript) :
    onBytes G x b loc (Fixture.service r ids).view out ↔
      out = some (Core.record (Fixture.observe s r ids g x b)) := by
  rw [transcript]
  cases g
  · rw [Fixture.original s r ids x b (hg.resolve_left (by decide))]
    rfl
  · rw [Fixture.pointwise]
    rfl

theorem all_orders (s : CalendarTape.Device.Plan) (ids : Bus.Ids)
    (hg : g = true ∨ ¬Call.excluded (Fixture.service r ids).view)
    (q : Bus.Channel r → CalendarTape.Device.Plan) :
    Fixture.observe s r ids g x b =
      Bus.Channel.observe q g x b (Fixture.service r ids) := by
  rw [Fixture.observe_eq _ _ _ _ _ _ hg,Bus.Channel.observe,
    CalendarTape.Device.observe_eq _ _ _ _ _ hg]

theorem channel_law (s : Bus.Channel r → CalendarTape.Device.Plan)
    (C : Correctness.Gates (select true r)) {μ : PMF (Bus.Channel r)}
    (hf : Bus.Channel.Fair μ) (out : Bus.Channel r → Option _root_.ExpLUT.Transcript)
    (ho : ∀ h, onBytes (g:=true) (r:=r) C x b loc h.view (out h)) :
    μ.map out = ((select true r).tmJoint (wiring calendar_fits Block.date x b)).map
      (some ∘ Core.record) := by
  simp only [channel (g:=true) (r:=r) C x b loc s _ (Or.inl rfl)] at ho
  have he : out = (some ∘ Core.record) ∘ Bus.Channel.observe s true x b := funext ho
  rw [he,← PMF.map_comp,Bus.Channel.joint s x b hf]
  rfl

theorem scheduled (s : Bus.Channel r → CalendarTape.Device.Plan)
    (C : Correctness.Gates (select true r))
    (h : Bus.Channel r) :
    ∃! out, onBytes (g:=true) (r:=r) C x b loc h.view out := by
  simp only [channel (g:=true) (r:=r) C x b loc s h (Or.inl rfl)]
  exact ⟨_,rfl,fun _ hy => hy⟩

#print axioms transcript
#print axioms channel
#print axioms generated
#print axioms all_orders
#print axioms channel_law
#print axioms scheduled
end Radix
end

end VerifiedGate
