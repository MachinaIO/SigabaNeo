import PE.ExpLUT.Practical.CoinLoader
import PE.ExpLUT.Practical.FiniteInstances

/-! Composition of saved-tape programs under the existing practical wiring.
All results here require the four deterministic program implementations. -/

namespace AdvancedEncryption.ExpLUT.Practical.CoinLoader
open SigabaNeo Cslib Cslib.Probability FinitePE
noncomputable section

variable {p : Params}

structure Programs (C : Core p) where
  setup : Program C.setup
  keyGen : Program C.keyGen
  enc : Program C.enc
  dec : Program C.dec

namespace Programs
variable {C : Core p} (B : Programs C)

theorem dec_deterministic : B.dec.compile.Deterministic := B.dec.deterministic C.deterministic

def replay (w : Core.Wiring) (tape ps pk pe pd : List Bool) :
    ProbComp (Bool × Core.Transcript) := do
  let (hs, a) ← FiniteTM.replay B.setup.compile w.setupInput (tape.take C.setup.coinCount ++ ps)
  let rest := tape.drop C.setup.coinCount
  let (hk, k) ← FiniteTM.replay B.keyGen.compile (w.keyInput a) (rest.take C.keyGen.coinCount ++ pk)
  let (he, t) ← FiniteTM.replay B.enc.compile (w.encInput a) (rest.drop C.keyGen.coinCount ++ pe)
  let (hd, d) ← FiniteTM.replay B.dec.compile (w.decInput a k t) pd
  return (hs && hk && he && hd, a, k, t, d)

theorem joint_fixed (w : Core.Wiring) (h : w.Valid C) (tape ps pk pe pd : List Bool)
    (ht : tape.length = C.tapeLength)
    (hs : ps.length = C.setup.coinCount + 2 + B.setup.time)
    (hk : pk.length = C.keyGen.coinCount + 2 + B.keyGen.time)
    (he : pe.length = C.enc.coinCount + 2 + B.enc.time)
    (hd : pd.length = C.dec.coinCount + 2 + B.dec.time) :
    B.replay w tape ps pk pe pd = pure (true, C.transcript w tape) := by
  let s := tape.take C.setup.coinCount
  let rest := tape.drop C.setup.coinCount
  let r := rest.take C.keyGen.coinCount
  let e := rest.drop C.keyGen.coinCount
  let a := C.setup.eval w.setupInput s
  let k := C.keyGen.eval (w.keyInput a) r
  let t := C.enc.eval (w.encInput a) e
  unfold Core.tapeLength at ht
  have hsc : s.length = C.setup.coinCount := by simp only [s, List.length_take]; omega
  have hkc : r.length = C.keyGen.coinCount := by
    simp only [r, rest, List.length_take, List.length_drop]; omega
  have hec : e.length = C.enc.coinCount := by
    simp only [e, rest, List.length_drop]; omega
  have ha := C.setup.mem_law w.setupInput s hsc
  have hkey := C.keyGen.mem_law (w.keyInput a) r hkc
  have hct := C.enc.mem_law (w.encInput a) e hec
  have first := B.setup.fixed w.setupInput s ps h.setup hsc hs
  have second := B.keyGen.fixed (w.keyInput a) r pk (h.keyGen a ha) hkc hk
  have third := B.enc.fixed (w.encInput a) e pe (h.enc a ha) hec he
  have last := B.dec.fixed (w.decInput a k t) [] pd (h.dec a ha k hkey t hct)
    C.deterministic.symm hd
  rw [List.nil_append] at last
  dsimp only [t, k, a, e, r, rest, s] at first second third last
  simp only [replay, first, second, third, last, pure_bind]
  rfl

/-- The device's physical tape can be interleaved across stage boundaries.
The same permutation is used for the loaded replay and all four halt flags. -/
theorem dispatch_fixed (w : Core.Wiring) (hw : w.Valid C) (gpu : _root_.ExpLUT.Device)
    (π : Equiv.Perm (Fin C.tapeLength)) (h : C.Refines gpu w π)
    (tape ps pk pe pd : List Bool) (ht : tape.length = C.tapeLength)
    (hs : ps.length = C.setup.coinCount + 2 + B.setup.time)
    (hk : pk.length = C.keyGen.coinCount + 2 + B.keyGen.time)
    (he : pe.length = C.enc.coinCount + 2 + B.enc.time)
    (hd : pd.length = C.dec.coinCount + 2 + B.dec.time) :
    (fun t => if t.1 then some (Core.record t.2) else none) <$>
      B.replay w (FiniteSampler.Draw.permute C.tapeLength π tape) ps pk pe pd =
      pure (_root_.ExpLUT.execute gpu w.inputs (C.coins tape)) := by
  rw [B.joint_fixed w hw _ ps pk pe pd (by simp [FiniteSampler.Draw.permute]) hs hk he hd,
    map_pure, C.dispatch_fixed gpu w π h tape ht]
  rfl

def joint (w : Core.Wiring) : PMF Core.Transcript :=
  (B.setup.compile.run w.setupInput).bind fun a =>
  (B.keyGen.compile.run (w.keyInput a)).bind fun k =>
  (B.enc.compile.run (w.encInput a)).bind fun t =>
  (B.dec.compile.run (w.decInput a k t)).map fun d => (a,k,t,d)

theorem joint_eq (w : Core.Wiring) (hw : w.Valid C) : B.joint w = C.tmJoint w := by
  rw [joint, C.joint_run w hw, Core.joint, B.setup.run _ hw.setup]
  apply PMF.bind_congr_on_support
  intro a ha
  rw [B.keyGen.run _ (hw.keyGen a ha)]
  apply PMF.bind_congr_on_support
  intro k hk
  rw [B.enc.run _ (hw.enc a ha)]
  apply PMF.bind_congr_on_support
  intro t ht
  rw [B.dec.run _ (hw.dec a ha k hk t ht), Stage.law, C.deterministic,
    BitString.uniformList_zero, PMF.pure_map, PMF.pure_map]

theorem device_law (H : Fits p) (P : SpectralSampler.Profile p) (D : BlockSampler.Tables p)
    (F : BP p) (X : Attr p) (msg : Bool)
    (programs : Programs (core H P factors D)) (gpu : _root_.ExpLUT.Device)
    (π : Equiv.Perm (Fin (core H P factors D).tapeLength))
    (h : (core H P factors D).Refines gpu (wiring H F X msg) π) :
    (core H P factors D).gpuJoint gpu (wiring H F X msg) =
      (programs.joint (wiring H F X msg)).map (some ∘ Core.record) := by
  rw [programs.joint_eq _ (valid H P factors D F X msg)]
  exact FinitePE.device_law H P D F X msg gpu π h

end Programs
end
end AdvancedEncryption.ExpLUT.Practical.CoinLoader
