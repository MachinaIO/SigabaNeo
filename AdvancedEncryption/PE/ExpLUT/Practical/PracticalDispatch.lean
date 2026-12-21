import PE.ExpLUT.Practical.PracticalStages
import PE.ExpLUT.Practical.FiniteSampler
import PE.ExpLUT.Practical.Host

/-!
# Dispatch, saved tapes and the reference machines

The host semantics retains a scheduling error as `none`. A refinement obligation
relates actual device transformers to each encoded stage at each reachable input.
Theorems here do not instantiate that obligation for any particular PTX artifact.
-/

namespace AdvancedEncryption.ExpLUT.Practical

open SigabaNeo Cslib FiniteSampler
noncomputable section

/-- One scheduled device call, with a supplied permutation of bit addresses. -/
theorem Stage.dispatch_run (s : Stage) (gpu : _root_.ExpLUT.Device)
    (op : _root_.ExpLUT.Stage) (x : List Bool) (hx : x.length ≤ s.inputBound)
    (π : Equiv.Perm (Fin s.coinCount))
    (h : ∀ r : List Bool, r.length = s.coinCount →
      gpu op x r = s.eval x (Draw.permute s.coinCount π r)) :
    (BitString.uniformList s.coinCount).map (_root_.ExpLUT.dispatch gpu op x) =
      (s.tm.run x).map some := by
  rw [s.run x hx]
  exact Draw.coupling ⟨s.coinCount, s.eval x⟩ π _ some (fun r hr => by
    rw [_root_.ExpLUT.dispatch_eq, h r hr])

#print axioms Stage.dispatch_run

namespace Core

variable {p : Params} (C : Core p)

def deviceSpec : _root_.ExpLUT.Device
  | .setup => C.setup.eval
  | .keyGen => C.keyGen.eval
  | .enc => C.enc.eval
  | .dec => C.dec.eval

def Wiring.inputs (w : Wiring) : _root_.ExpLUT.Inputs :=
  ⟨w.setupInput, w.keyInput, w.encInput, w.decInput⟩

def coins (tape : List Bool) : _root_.ExpLUT.Coins :=
  let rest := tape.drop C.setup.coinCount
  ⟨tape.take C.setup.coinCount, rest.take C.keyGen.coinCount, rest.drop C.keyGen.coinCount⟩

def record (t : Transcript) : _root_.ExpLUT.Transcript := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

theorem protocol_record (w : Wiring) (tape : List Bool) :
    _root_.ExpLUT.protocol C.deviceSpec w.inputs (C.coins tape) =
      record (C.transcript w tape) := rfl

variable (gpu : _root_.ExpLUT.Device) (w : Wiring)
    (π : Equiv.Perm (Fin C.tapeLength))

/-- The joint permutation is applied before the sequential split, allowing
interleaving across stage boundaries. The calls on the left see the physical tape. -/
def Refines : Prop :=
  ∀ tape : List Bool, tape.length = C.tapeLength →
    _root_.ExpLUT.CallsAgree gpu C.deviceSpec w.inputs (C.coins tape)
      (C.coins (Draw.permute C.tapeLength π tape))

/-- With the same logical indexing, stage proofs on bounded inputs suffice.
The wiring may depend on prior outputs, so its validity is used at every call. -/
theorem refines_of_stages (hv : w.Valid C)
    (hs : ∀ x r : List Bool, x.length ≤ C.setup.inputBound → r.length = C.setup.coinCount →
      gpu .setup x r = C.setup.eval x r)
    (hk : ∀ x r : List Bool, x.length ≤ C.keyGen.inputBound → r.length = C.keyGen.coinCount →
      gpu .keyGen x r = C.keyGen.eval x r)
    (he : ∀ x r : List Bool, x.length ≤ C.enc.inputBound → r.length = C.enc.coinCount →
      gpu .enc x r = C.enc.eval x r)
    (hd : ∀ x : List Bool, x.length ≤ C.dec.inputBound → gpu .dec x [] = C.dec.eval x []) :
    C.Refines gpu w (Equiv.refl _) := by
  intro tape ht
  have hperm : Draw.permute C.tapeLength (Equiv.refl _) tape = tape :=
    BitString.ofFn_ofList ht
  rw [hperm]
  let bits := C.coins tape
  let a := C.setup.eval w.setupInput bits.setup
  let k := C.keyGen.eval (w.keyInput a) bits.keyGen
  let t := C.enc.eval (w.encInput a) bits.enc
  unfold tapeLength at ht
  have hsc : bits.setup.length = C.setup.coinCount := by
    simp only [bits, coins, List.length_take]; omega
  have hkc : bits.keyGen.length = C.keyGen.coinCount := by
    simp only [bits, coins, List.length_take, List.length_drop]; omega
  have hec : bits.enc.length = C.enc.coinCount := by
    simp only [bits, coins, List.length_drop]; omega
  have ha := C.setup.mem_law w.setupInput bits.setup hsc
  have hkey := C.keyGen.mem_law (w.keyInput a) bits.keyGen hkc
  have hct := C.enc.mem_law (w.encInput a) bits.enc hec
  exact ⟨hs _ _ hv.setup hsc, hk _ _ (hv.keyGen a ha) hkc,
    he _ _ (hv.enc a ha) hec, hd _ (hv.dec a ha k hkey t hct)⟩

def gpuJoint : PMF (Option _root_.ExpLUT.Transcript) :=
  (BitString.uniformList C.tapeLength).map
    (fun tape => _root_.ExpLUT.execute gpu w.inputs (C.coins tape))

theorem dispatch_fixed (h : C.Refines gpu w π)
    (tape : List Bool) (ht : tape.length = C.tapeLength) :
    _root_.ExpLUT.execute gpu w.inputs (C.coins tape) =
      some (record (C.transcript w (Draw.permute C.tapeLength π tape))) := by
  rw [_root_.ExpLUT.execute_eq (h tape ht), protocol_record]

/-- Pointwise agreement with the four actual machine replays, including their halt
flags. A machine timeout or a failed schedule would produce `none`. -/
theorem dispatch_tm_fixed (hv : w.Valid C) (h : C.Refines gpu w π)
    (tape ps pk pe pd : List Bool) (ht : tape.length = C.tapeLength)
    (hs : ps.length = C.setup.inputBound + C.setup.outputBound + 2)
    (hk : pk.length = C.keyGen.inputBound + C.keyGen.outputBound + 2)
    (he : pe.length = C.enc.inputBound + C.enc.outputBound + 2)
    (hd : pd.length = C.dec.inputBound + C.dec.outputBound + 2) :
    (fun t => if t.1 then some (record t.2) else none) <$>
      C.tmTranscript w (Draw.permute C.tapeLength π tape) ps pk pe pd =
      pure (_root_.ExpLUT.execute gpu w.inputs (C.coins tape)) := by
  rw [C.joint_fixed w hv _ ps pk pe pd (by simp [Draw.permute]) hs hk he hd,
    map_pure, C.dispatch_fixed gpu w π h tape ht]
  rfl

/-- This equality includes the whole transcript and preserves the option wrapper. -/
theorem dispatch_joint (h : C.Refines gpu w π) :
    C.gpuJoint gpu w = (C.joint w).map (some ∘ record) := by
  rw [C.joint_tape w]
  exact Draw.coupling ⟨C.tapeLength, C.transcript w⟩ π _ (some ∘ record)
    (C.dispatch_fixed gpu w π h)

/-- Scheduled device executions and `Machine.run` agree under the same two
obligations as the fixed-run theorem, with all logical coins now averaged out. -/
theorem dispatch_tm_joint (hv : w.Valid C) (h : C.Refines gpu w π) :
    C.gpuJoint gpu w = (C.tmJoint w).map (some ∘ record) := by
  rw [C.joint_run w hv, C.dispatch_joint gpu w π h]

#print axioms protocol_record
#print axioms refines_of_stages
#print axioms dispatch_fixed
#print axioms dispatch_tm_fixed
#print axioms dispatch_joint
#print axioms dispatch_tm_joint

end Core
end
end AdvancedEncryption.ExpLUT.Practical
