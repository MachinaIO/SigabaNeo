import VerifiedGate.FileDriver
import PE.ExpLUT.Practical.Correctness.FileReliability

/-! The generated files drive the parsed PTX source on every tape. Execution is unique, including abort and wrong-length inputs. -/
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
open SigabaNeo.Tape.Reject Cslib.Probability
noncomputable section

variable {p : Params} {C : Core p} {H : Fits p} {u : Listing.Builder}
    {args f : Listing.Files} (good : Listing.Ready u H args f C)
    (d : C.dec.coinCount = 0) (F : FinitePE.BP p) (x : Attr p) (b : Bool) (a : Address)


def expected (C : Core p) (w : Core.Wiring) (raw : ByteArray) :=
  if raw.size * 8 = C.tapeLength then
    some (Core.record (C.transcript w (Entropy.bits raw)))
  else none

include good d in
theorem path (raw : ByteArray) (z : Option _root_.ExpLUT.Transcript) :
    process (fromText source a) (Listing.put f) (wiring H F x b).inputs raw z ↔ z = expected C (wiring H F x b) raw := by
  let h := good.generated.2.2
  rw [installed _ _ _ _ good.loaded h.stages d,from_source,
    Entropy.path _ _ (h.valid F x b),Entropy.result,expected]
  by_cases hl : raw.size * 8 = C.tapeLength
  · have t := (Entropy.length raw).trans hl
    simp only [hl,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    rw [exact_dispatch _ _ (h.valid F x b) _ t]
  · simp [hl]

include good d in
theorem saved (raw : ByteArray) (len : raw.size * 8 = C.tapeLength)
    (ps pk pe pd : List Bool)
    (hs : ps.length = Listing.padding f .setup) (hk : pk.length = Listing.padding f .keyGen)
    (he : pe.length = Listing.padding f .enc) (hd : pd.length = Listing.padding f .dec)
    (z : Option _root_.ExpLUT.Transcript)
    (hz : process (fromText source a) (Listing.put f) (wiring H F x b).inputs raw z) :
    (fun t => if t.1 then some (Core.record t.2) else none) <$>
        Listing.replay f (wiring H F x b) (Entropy.bits raw) ps pk pe pd = pure z := by
  rw [(path good d F x b a raw z).mp hz,expected,ite_eq_left len,
    good.generated.2.2.fixed _ _ _ _ _ _ _ _ ((Entropy.length raw).trans len) hs hk he hd,map_pure]
  rfl

include good d in
theorem answer (ha : F.result x = 0) (raw : ByteArray) (z : _root_.ExpLUT.Transcript)
    (hz : process (fromText source a) (Listing.put f) (wiring H F x b).inputs raw (some z)) :
    Verdict b (z.setup,z.keyGen,z.enc,z.dec) := by
  rw [path good d F x b a,expected] at hz
  split at hz
  · cases hz
    exact good.generated.2.2.answer F x b ha _
  · contradiction

variable {s k e : ℕ} (sizes : Entropy.Words C s k e)
  (out : ByteArray → Option _root_.ExpLUT.Transcript)

include good sizes in
theorem joint (ho : ∀ raw, process (fromText source a) (Listing.put f)
    (wiring H F x b).inputs raw (out raw)) :
    (Entropy.ideal ((s+k+e)*8)).map out =
      (Listing.joint f (wiring H F x b)).map (some ∘ Core.record) := by
  let h := good.generated.2.2
  rw [h.law]
  exact source_joint sizes (Listing.decode h.stages) (wiring H F x b) (h.valid F x b) a out fun raw => by
    have y := ho raw
    rw [installed (fromText source a) (Listing.put f) (wiring H F x b).inputs raw good.loaded
      h.stages sizes.2.2.2] at y
    exact y

include good sizes in
theorem failure (ho : ∀ raw, process (fromText source a) (Listing.put f)
    (wiring H F x b).inputs raw (out raw)) :
    chance ((Entropy.ideal ((s+k+e)*8)).map out) (Miss b) = Listing.failure H F x b f := by
  rw [FileDriver.joint good F x b a sizes out ho,chance_map]
  rfl

include good sizes in
theorem transfer (ho : ∀ raw, process (fromText source a) (Listing.put f)
    (wiring H F x b).inputs raw (out raw)) {q : PMF ByteArray} {δ : ENNReal}
    (h : CloseTo q (Entropy.ideal ((s+k+e)*8)) δ) :
    CloseTo (q.map out) ((Listing.joint f (wiring H F x b)).map (some ∘ Core.record)) δ := by
  rw [← FileDriver.joint good F x b a sizes out ho]
  exact h.map _

/-- Generation is part of the probability experiment. The runner receives
the four recovered files. A loader failure and a wrong tape length both
return no transcript. -/
def experiment (u : Listing.Builder) (args : Listing.Files) (n : ℕ)
    (run : Listing.Files → ByteArray → Option _root_.ExpLUT.Transcript) :=
  (Listing.deliver u args).bind fun files =>
    match files with
    | none => PMF.pure none
    | some c => (Entropy.ideal n).map (run c)

include good sizes in
theorem end_to_end (run : Listing.Files → ByteArray → Option _root_.ExpLUT.Transcript)
    (ok : ∀ raw, process (fromText source a) (Listing.put f) (wiring H F x b).inputs raw (run f raw)) :
    experiment u args ((s+k+e)*8) run = (C.tmJoint (wiring H F x b)).map (some ∘ Core.record) := by
  rw [experiment,good.exact,PMF.pure_bind]
  exact (FileDriver.joint good F x b a sizes (run f) ok).trans
    (congrArg (fun q => PMF.map (some ∘ Core.record) q) (good.generated.2.2.law F x b))

#print axioms path
#print axioms saved
#print axioms answer
#print axioms FileDriver.joint
#print axioms FileDriver.failure
#print axioms FileDriver.transfer
#print axioms end_to_end
end
end FileDriver

end VerifiedGate
