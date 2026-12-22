import PE.ExpLUT.Practical.CircuitUniformKeyBody

/-! Compilation boundary shared by the three fixed-tape key procedures.
The validation pass re-encodes both halves of the master and the entire
padded branching program before accepting the input. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.EncNet (Frame)
variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
open CoinLoader.Gates Cslib.Probability BlockSampler

open ExpLUTSaved.KeyNet (Run input work stage Size classicalRun)
def Body (m u : ℕ) (R : Run p) :=
  ∀ {S : Type} {G : Ctx S} {K : S → PK p} {T : S → Trap p} {F : S → BP p}
    {w : S → List Bool}, PublicW p G K → TrapW p G T → DecNet.Program p G F →
    Bits G m w → Build G u (KeyW p) (fun t => R (F t) (K t) (T t) (w t))

variable {R : Run p} {h : FinitePE.Fits p}
@[macro_inline] def build (h : FinitePE.Fits p) (l : Body m u R) :
    Build (initial m (input h).bits) (work h u) (Encoded (keyCode h))
      (fun t => ((input h).get t.2.val).bind fun a => R a.2 a.1.1 a.1.2 t.1.val) := by
  apply Build.bind (parse (DecNet.keyInput h)) (se _)
  intro D e x v
  obtain ⟨_,s,y,z,w,g⟩ := l v.1.1 v.1.2 v.2 (tapeBits e)
  exact ⟨_,s,y,z,((parseq h).vec _).out w,g⟩

@[macro_inline] def file (h : FinitePE.Fits p) (l : Body m u R) :
    File m (input h).bits (work h u) := emit (build h l)

theorem valid (h : FinitePE.Fits p) (l : Body m u R) :
    Valid (stage h m R) (work h u) (file h l) :=
  emit_valid (s := stage h m R) (build h l) rfl (fun _ => rfl)

theorem size (h : FinitePE.Fits p) (l : Body m u R) :
    Size h m u R (valid h l).circuit := by
  have v := (valid h l).complete
  exact ⟨v.cellCount,v.gateBound,v.cost,v.words⟩

variable (h : FinitePE.Fits p) (z : Initialized J.profile f) (g : BlockSampler.Factors)
  (L : Limits J.profile k) (W : WideEnough p k)
def classicalBody : Body (keyBits p) (bodyCost p k g) (classicalRun h z g) := by
  intro S G K T F w
  exact bodyNet h L W z g

def classicalFile : File (keyBits p) (input h).bits (work h (bodyCost p k g)) :=
  file h (classicalBody h z g L W)

theorem classical_valid :
    Valid (FinitePE.core h J.profile g (generated J.profile f z)).keyGen
      (work h (ExpLUTSaved.KeyNet.bodyCost p k g)) (classicalFile h z g L W) :=
  valid h (classicalBody h z g L W)

end
end ExpLUTSaved.Uniform.KeyNet
