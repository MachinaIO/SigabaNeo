import PE.ExpLUT.Practical.CircuitFast.Retry

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v d : ℕ} {α β : Type}
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {X : S → Seeds P} {A : S → Input p} {c : S → List Bool}
open CDT.Moving DecNet
variable (h : FinitePE.Fits p) (L : Limits P k) (W : WideEnough p k)
  (z : BlockSampler.Initialized P f) (d : ℕ)
open CoinLoader.Gates Cslib.Probability Reliability BlockSampler

def bitsNeeded (p : Params) (r extra : ℕ) :=
  Extension.tapeBits (Extension.slots p) (ColumnRetry.region p r) extra

def keyCost (p : Params) (k d : ℕ) (a : Extension.Profile) (r extra : ℕ) :=
  Indexed.totalCost p (Indexed.span a) extra (rowCost p k d r)

abbrev runKey (d : ℕ) (z : Initialized P f) (a : Extension.Profile) (r extra : ℕ) : Run p :=
  fun F K T => RadixTwo.key d P (generated P f z) r F K T a extra

include h L W z in
theorem fastBody (a : Extension.Profile) (r extra : ℕ) :
    Body (bitsNeeded p r extra) (keyCost p k d a r extra) (runKey d z a r extra) := by
  intro S G K T F c b t w tape
  apply Indexed.readKey h a (post := fun s v => (RadixTwo.rows d P (generated P f z)
    r (F s) (K s) (T s) v).read) tape
  intro D e x v y l
  exact retryRows h L W z d ((publicParser h).stable e b) (sv _ (sv _ (sv _ sz)) e t)
    ((bpParser h).stable e w) v l

/-- The same circuit has the stage semantics and the codec-specific size witness.
The body always reserves r complete trials per row and 1+extra per extension slot. -/
def Compiled (h : FinitePE.Fits p) (z : Initialized P f)
    (d : ℕ) (a : Extension.Profile) (r extra : ℕ) :=
  ∃ C : Circuit (RadixTwo.core d P (generated P f z) r h a extra).keyGen,
    Size h (bitsNeeded p r extra) (keyCost p (publicWidth P) d a r extra) (runKey d z a r extra) C ∧
    Complete (RadixTwo.core d P (generated P f z) r h a extra).keyGen
      (work h (keyCost p (publicWidth P) d a r extra)) C

theorem completeFast (rt : Roots P) (a : Extension.Profile) (r extra : ℕ) :
    Compiled h z d a r extra := by
  obtain ⟨l,w⟩ := publicWidths h z rt
  obtain ⟨C,ok⟩ := realize h (fastBody h l w z d a r extra)
  exact ⟨C,ok,complete ok⟩

theorem smallFast (a : Extension.Profile) (r extra : ℕ) :
    Compiled small_fits smallInitialized 3 a r extra :=
  completeFast small_fits smallInitialized 3 smallRoots a r extra

theorem noisyFast (a : Extension.Profile) (r extra : ℕ) :
    Compiled noisy_fits noisyInitialized 3 a r extra :=
  completeFast noisy_fits noisyInitialized 3 noisyRoots a r extra

theorem calendarFast (a : Extension.Profile) (r extra : ℕ) :
    Compiled calendar_fits calendarInitialized 14 a r extra :=
  completeFast calendar_fits calendarInitialized 14 calendarRoots a r extra

end
end ExpLUTSaved.KeyNet.Fast
