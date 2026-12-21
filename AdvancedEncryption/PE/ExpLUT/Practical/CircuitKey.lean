import PE.ExpLUT.Practical.CircuitKeyStage

/-! Classical key generation at the three concrete cores. All quantized
constant widths are chosen independently of the physical input and tape. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open CDT.Moving
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
open CoinLoader.Gates Cslib.Probability BlockSampler

variable (h : FinitePE.Fits p) (z : Initialized P f) (g : BlockSampler.Factors)
abbrev classicalRun (h : FinitePE.Fits p) (z : Initialized P f) (g : BlockSampler.Factors) :=
  keyGen h P g (generated P f z)

theorem classicalBody (L : Limits P k) (W : WideEnough p k) :
    Body (keyBits p) (bodyCost p k g) (classicalRun h z g) := by
  intro S G K T F w
  exact bodyNet h L W z g

theorem core_keyGen (L : Limits P k) (W : WideEnough p k) :
    ∃ C : Circuit (FinitePE.core h P g (generated P f z)).keyGen,
      Size h (keyBits p) (bodyCost p k g) (classicalRun h z g) C :=
  realize h (classicalBody h z g L W)

theorem classicalLaw {C : Circuit (FinitePE.core h P g (generated P f z)).keyGen}
    (ok : Size h (keyBits p) (bodyCost p k g) (classicalRun h z g) C)
    (F : BP p) (K : PK p) (T : Trap p) :
    let _ : NeZero p.q := ⟨h.hq.ne'⟩
    (program C).compile.run ((input h).code.enc ((K,T),F)) =
      (proceed (extensionDraw p g).law fun v =>
        (independent fun i => output (target K T F v i) P (generated P f z)).map
          (fun a => a.bind (checkedKey v))).map (keyCode h).put := by
  exact (onInput ok F K T).1.trans (congrArg (PMF.map (keyCode h).put)
    (keyGen_law h P g (generated P f z) F K T))

theorem classicalExists (r : Roots P) :
    ∃ k, Limits P k ∧ WideEnough p k ∧
      ∃ C : Circuit (FinitePE.core h P g (generated P f z)).keyGen,
        Size h (keyBits p) (bodyCost p k g) (classicalRun h z g) C := by
  obtain ⟨k,l,w⟩ := allWidths h z r
  exact ⟨k,l,w,core_keyGen h z g l w⟩

theorem smallKey :
    ∃ k, Limits smallProfile k ∧ WideEnough AdvancedEncryption.ExpLUT.Practical.small k ∧
      ∃ C : Circuit smallPE.keyGen,
        Size small_fits (keyBits AdvancedEncryption.ExpLUT.Practical.small) (bodyCost AdvancedEncryption.ExpLUT.Practical.small k factors) (classicalRun small_fits smallInitialized factors) C :=
  classicalExists small_fits smallInitialized factors smallRoots

theorem noisyKey :
    ∃ k, Limits noisyProfile k ∧ WideEnough smallNoisy k ∧
      ∃ C : Circuit noisyPE.keyGen,
        Size noisy_fits (keyBits smallNoisy) (bodyCost smallNoisy k factors) (classicalRun noisy_fits noisyInitialized factors) C :=
  classicalExists noisy_fits noisyInitialized factors noisyRoots

theorem calendarKey :
    ∃ k, Limits calendarProfile k ∧ WideEnough calendar k ∧
      ∃ C : Circuit calendarPE.keyGen,
        Size calendar_fits (keyBits calendar) (bodyCost calendar k factors)
          (classicalRun calendar_fits calendarInitialized factors) C :=
  classicalExists calendar_fits calendarInitialized factors calendarRoots

end
end ExpLUTSaved.KeyNet
