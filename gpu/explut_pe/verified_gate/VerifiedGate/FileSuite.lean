import VerifiedGate.Files

/-! One fixed transition function and one clock polynomial for all eight program sets and their PTX semantics. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.FinitePE
open AdvancedEncryption.ExpLUT.Practical.Correctness
open AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler
open scoped ENNReal
open ExpLUTSaved.Uniform
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace FileDriver
open SigabaNeo.Tape.Reject
open Listing (Builder Files Ready)
noncomputable section

/-- For the same generator, all program bytes and stage reservations
are fixed before any protocol inputs are supplied. -/
def Supports {p : Params} (u : Builder) (H : Fits p)
    (args f : Files) (C : Core p) : Prop :=
  Ready u H args f C ∧
  ∃ n, n * 8 = C.tapeLength ∧
    ∀ (F : FinitePE.BP p) (x : Attr p) (b : Bool) (a : Address),
    let w := wiring H F x b
    let valid := fun out : ByteArray → Option _root_.ExpLUT.Transcript =>
      ∀ raw, process (fromText source a) (Listing.put f) w.inputs raw (out raw)
    (∃! out, valid out) ∧
    (∀ (run : Files → ByteArray → Option _root_.ExpLUT.Transcript), valid (run f) →
      experiment u args n run = (C.tmJoint w).map (some ∘ Core.record)) ∧
    (∀ out, valid out →
      chance ((Entropy.ideal n).map out) (Miss b) = Listing.failure H F x b f) ∧
    (F.result x = 0 → ∀ raw z, process (fromText source a) (Listing.put f) w.inputs raw (some z) →
      Verdict b (z.setup,z.keyGen,z.enc,z.dec))

theorem supports {p : Params} {C : Core p} {H : Fits p} {u : Builder} {args f : Files}
    (good : Ready u H args f C) {s k e : ℕ} (sizes : Entropy.Words C s k e) :
    Supports u H args f C := by
  refine ⟨good,(s+k+e)*8,sizes.aligned,?_⟩
  intro F x b a
  refine ⟨?_,end_to_end good F x b a sizes,FileDriver.failure good F x b a sizes,
    answer good sizes.2.2.2 F x b a⟩
  exact ⟨expected C (wiring H F x b),
    fun t => (path good sizes.2.2.2 F x b a t _).mpr rfl,
    fun _ h => funext fun t => (path good sizes.2.2.2 F x b a t _).mp (h t)⟩

def Suite (u : Builder) : Prop :=
  Supports u small_fits Listing.smallPERequest Listing.smallPEFiles smallPE ∧
  Supports u noisy_fits Listing.noisyPERequest Listing.noisyPEFiles noisyPE ∧
  Supports u calendar_fits Listing.calendarPERequest Listing.calendarPEFiles calendarPE ∧
  Supports u small_fits Listing.small23Request Listing.small23Files ColumnRetry.small23 ∧
  Supports u noisy_fits Listing.noisy23Request Listing.noisy23Files ColumnRetry.noisy23 ∧
  Supports u calendar_fits Listing.calendarFivePERequest Listing.calendarFivePEFiles Extension.calendarFivePE ∧
  Supports u calendar_fits Listing.calendar23Request Listing.calendar23Files ColumnRetry.calendar23 ∧
  Supports u calendar_fits Listing.calendar64Request Listing.calendar64Files ColumnRetry.calendar64

theorem suite (u : Builder) : Suite u :=
  ⟨supports (Listing.smallPE_ready u) Entropy.small_words,
   supports (Listing.noisyPE_ready u) Entropy.noisy_words,
   supports (Listing.calendarPE_ready u) Entropy.calendar_words,
   supports (Listing.small23_ready u) Entropy.small23_words,
   supports (Listing.noisy23_ready u) Entropy.noisy23_words,
   supports (Listing.calendarFivePE_ready u) Entropy.calendarFive_words,
   supports (Listing.calendar23_ready u) Entropy.calendar23_words,
   supports (Listing.calendar64_ready u) Entropy.calendar64_words⟩

theorem one_generator :
    ∃ u : Builder, (∀ n, (u.machine n).descLen = (u.machine 0).descLen) ∧
      (∀ n, (u.machine n).time = u.c*(n+1)^u.e) ∧ Suite u := by
  obtain ⟨u⟩ := Tables.universal_packet
  exact ⟨u,u.constant,u.clock,suite u⟩

#print axioms supports
#print axioms suite
#print axioms one_generator
end
end FileDriver

end VerifiedGate
