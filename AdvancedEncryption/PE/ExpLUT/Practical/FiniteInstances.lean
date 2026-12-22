import PE.ExpLUT.Practical.FiniteCore
import PE.ExpLUT.Practical.Instances
import PE.ExpLUT.Practical.PracticalTables

/-! Closed profiles and saved-tape interfaces for the practical machines. -/
namespace AdvancedEncryption.ExpLUT.Practical.FinitePE
open SigabaNeo Cslib Cslib.Probability BlockSampler SpectralSampler FiniteSampler
noncomputable section

def smallPE : Core small :=
  core small_fits smallProfile factors (generated smallProfile factors smallInitialized)

def noisyPE : Core smallNoisy :=
  core noisy_fits noisyProfile factors (generated noisyProfile factors noisyInitialized)

def calendarPE : Core calendar :=
  core calendar_fits calendarProfile factors (generated calendarProfile factors calendarInitialized)

theorem allocation {p : Params} (H : Fits p) (P : Profile p) (D : Tables p) :
    let C := core H P factors D
    C.setup.coinCount = setupBits p ∧ C.keyGen.coinCount = keyBits p ∧
      C.enc.coinCount = encBits p ∧ C.dec.coinCount = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Logical thread-major words to interleaved memory, with the bit
offset in each word unchanged. -/
def striped (threads count : ℕ) : Equiv.Perm (Fin (threads*count*64)) :=
  let transpose : Equiv.Perm (Fin (threads*count)) :=
    (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin threads) (Fin count))).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm count threads)))
  (finProdFinEquiv.symm.trans (Equiv.prodCongr transpose (Equiv.refl (Fin 64)))).trans
    finProdFinEquiv

theorem striped_law (threads count : ℕ) :
    (BitString.uniformList (threads*count*64)).map
      (Draw.permute _ (striped threads count)) = BitString.uniformList (threads*count*64) :=
  Draw.fair_permute _ _

variable {α β : Type} (a : Codec α) (b : Codec β) (n : ℕ)
  (run : α → List Bool → Option β) (x : α)

theorem encoded_fixed (w pad : List Bool) (hc : w.length = n)
    (hp : a.bits+b.bits+2 ≤ pad.length) :
    FiniteTM.replay (stage a b n run).tm (a.code.enc x) (w ++ pad) =
      pure (true, b.put (run x w)) := by
  rw [← stage_eval a b n run x w]
  exact Stage.fixed _ _ _ _ (le_of_eq (a.code.length x)) hc
    ((Nat.add_le_add_right (Nat.add_le_add (le_of_eq (a.code.length x))
      ((stage a b n run).bounded _ _)) 2).trans hp)

theorem encoded_law :
    (stage a b n run).tm.run (a.code.enc x) =
      ((BitString.uniformList n).map (run x)).map b.put := by
  rw [Stage.run _ _ (le_of_eq (a.code.length x)), Stage.law, PMF.map_comp]
  exact congrArg (fun g => (BitString.uniformList n).map g)
    (funext fun w => stage_eval a b n run x w)

variable {p : Params} (H : Fits p) (P : Profile p) (D : Tables p)
  (F : BP p) (X : Attr p) (msg : Bool)

theorem execution_law :
    (core H P factors D).tmJoint (wiring H F X msg) =
      (BitString.uniformList (core H P factors D).tapeLength).map
        ((core H P factors D).transcript (wiring H F X msg)) :=
  Core.tmJoint_tape _ _ (valid H P factors D F X msg)

/-- A device proof must cover reachable successful and aborted calls alike. -/
theorem device_law (gpu : _root_.ExpLUT.Device)
    (π : Equiv.Perm (Fin (core H P factors D).tapeLength))
    (h : (core H P factors D).Refines gpu (wiring H F X msg) π) :
    (core H P factors D).gpuJoint gpu (wiring H F X msg) =
      ((core H P factors D).tmJoint (wiring H F X msg)).map (some ∘ Core.record) :=
  Core.dispatch_tm_joint _ _ _ _ (valid H P factors D F X msg) h

#print axioms small_algOK
#print axioms smallNoisy_algOK
#print axioms small_width
#print axioms smallNoisy_width
#print axioms smallInstance
#print axioms smallNoisyInstance
#print axioms smallPE
#print axioms noisyPE
#print axioms calendarPE
#print axioms allocation
#print axioms striped_law
#print axioms encoded_fixed
#print axioms encoded_law
#print axioms execution_law
#print axioms device_law
end
end AdvancedEncryption.ExpLUT.Practical.FinitePE
