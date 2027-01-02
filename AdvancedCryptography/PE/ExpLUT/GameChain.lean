import PE.ExpLUT.Hybrid6
import PE.Utils.Game.OneSetup

/-!
# The hybrids as experiments with oracles (Theorem 2, the chain)

The adversary of `PE.AttributeHiding` interacts with the challenger through oracles. With the
challenger's secret the pair `(mpk, ct₀)` of the public key and the challenge for the message `0`
(`specV`), the key oracle answering from `mpk` only (any `KGi`; the real keys have the ideal law
`idealKeyLaw` of `M_F`, a function of `mpk`, by `keyLaw_eq_ideal`) and the challenge for `μ` the
shift of `c_m` by `⌊q/2⌉ · μ` (`shiftCT`, `encrypt_shift`), the hybrids of
`PE.ExpLUT.Hybrid*` become changes of the law `V x` of the secret for the selected attribute
`x` (as in `PE.RingBTVW.GameChain`):

* statistical steps (H1, H2, H3′, H5, H6) move the experiment by at most the step's distance
  (`gameV_close`, from `Generic.closeTo_runWith_setup_one`: the secret is drawn once);
* the circular Ring-LWE step (H3′ → H4) is an average over one instance (`gameV_bind`, from
  `Generic.runWith_bind_setup`): the whole experiment, as a function of the instance, is the
  distinguisher (`red`, `reduction_real`, `reduction_unif`).

`chain_real`: the real experiment (H0) is within `δ₁ + ε_fl + δ_T` of the experiment run on a real
circular Ring-LWE instance through `red`; `chain_ideal`: the experiment run on a uniform instance
through `red` is within `δ₅ + δ_T` of the ideal one (H6: `Setup`'s public key and the simulator's
uniform ciphertext).
-/

set_option linter.unusedSectionVars false

open SigabaNeo.Probability

namespace AdvancedCryptography.ExpLUT

open SigabaNeo.Lattices Matrix Cslib Cslib.Probability AdvancedCryptography.PE
open scoped ENNReal

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R] {S : Setting R} {Wb J Pos : Type}
  [Fintype Wb] [DecidableEq Wb] [Nonempty Wb] [Fintype J] [DecidableEq J] [Fintype Pos]
  [DecidableEq Pos]

instance finiteMPK : Finite (MPK S Wb J Pos) :=
  @Finite.of_injective _ _
    (@Finite.of_fintype _ (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance
      (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance
        (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance inferInstance)))))))
    (fun m : MPK S Wb J Pos => (m.B, m.H, m.a, m.A0, m.Ain, m.Aaut, m.d))
    (by rintro ⟨⟩ ⟨⟩ h; simp_all)

instance finiteCiphertext : Finite (Ciphertext S Wb J Pos) :=
  @Finite.of_injective _ _
    (@Finite.of_fintype _ (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance
      (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance
        (@instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance inferInstance)))))))
    (fun c : Ciphertext S Wb J Pos => (c.b, c.h, c.caut, c.cinBot, c.cin, c.c0, c.cm))
    (by rintro ⟨⟩ ⟨⟩ h; simp_all)

/-- The challenge for the message `m` from the challenge for `0`: `c_m + ⌊q/2⌉ m`. -/
def shiftCT (half m : R) (ct : Ciphertext S Wb J Pos) : Ciphertext S Wb J Pos :=
  { ct with cm := ct.cm + half * m }

theorem encrypt_shift (M : HelperMap S J) (w : ℕ) (half : R) (mpk : MPK S Wb J Pos) (x : Pos → ℕ)
    (m : R) (r : EncCoins S Wb J Pos) :
    encrypt M w half mpk x m r = shiftCT half m (encrypt M w half mpk x 0 r) := by
  simp [encrypt, shiftCT]

/-- **The simulator's ciphertext absorbs the message**: a uniform `c_m` shifted is uniform. -/
theorem ctU_shift (half m : R) : (ctU S Wb J Pos).map (shiftCT half m) = ctU S Wb J Pos := by
  unfold ctU
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, shiftCT]
  refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun h => ?_))
  exact uniform_bind_add (half * m) (fun cm =>
    (PMF.uniformOfFintype (Pos → Col S.τ → R)).bind fun cb =>
    (PMF.uniformOfFintype (Col S.τ → R)).bind fun c0 =>
    (PMF.uniformOfFintype (Pos → Dig S.τ → Col S.τ → R)).bind fun cin =>
    (PMF.uniformOfFintype (Fin S.b → Dig S.τ → Col S.τ → R)).map fun caut =>
      (⟨b, h, caut, cb, cin, c0, cm⟩ : Ciphertext S Wb J Pos))

variable (U : Universe) (half : R) (msgOf : U.Msg → R)
  (encMPK : MPK S Wb J Pos → List Bool) (encCT : Ciphertext S Wb J Pos → List Bool)
  (KGi : MPK S Wb J Pos → List Bool → PMF (List Bool)) (authB : List Bool → U.Attr → Bool)

/-- The challenger with the secret `(x, (mpk, ct₀))`, `(mpk, ct₀)` drawn from `V x` at the
selection of `x`. A key query authorized for `x` is answered with the empty word (it raises `bad`):
the oracle `oracleR` of the reduction, which never samples a key for an authorized query. -/
noncomputable def specV (V : U.Attr → PMF (MPK S Wb J Pos × Ciphertext S Wb J Pos)) :
    Generic.Spec U (U.Attr × MPK S Wb J Pos × Ciphertext S Wb J Pos) where
  setup x := (V x).map (x, ·)
  pub σ := encMPK σ.2.1
  key σ w := if authB w σ.1 then PMF.pure [] else KGi σ.2.1 w
  chal σ μ := PMF.pure (encCT (shiftCT half (msgOf μ) σ.2.2))
  auth := authB

/-- The observable law of the experiment of the program `prog` against `specV V`. -/
noncomputable def gameV {α : Type} (prog : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α)
    (V : U.Attr → PMF (MPK S Wb J Pos × Ciphertext S Wb J Pos)) :=
  (ProbOracleComp.runWith (Generic.oracle (specV U half msgOf encMPK encCT KGi authB V)) prog
    ({} : Generic.GState U (U.Attr × MPK S Wb J Pos × Ciphertext S Wb J Pos))).map Generic.obs

/-- **A statistical step of the experiment** costs the step's distance once. -/
theorem gameV_close {α : Type} (prog : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α)
    {V V' : U.Attr → PMF (MPK S Wb J Pos × Ciphertext S Wb J Pos)} {ε : ℝ≥0∞}
    (h : ∀ x, CloseTo (V x) (V' x) ε) :
    CloseTo (gameV U half msgOf encMPK encCT KGi authB prog V)
      (gameV U half msgOf encMPK encCT KGi authB prog V') ε := by
  unfold gameV
  exact (Generic.closeTo_runWith_setup_one (specV U half msgOf encMPK encCT KGi authB V)
    (fun x => (V' x).map (x, ·)) (fun x => (h x).map _) prog {}).map _

/-- An assumption step of the experiment: an average over one instance. -/
theorem gameV_bind {α : Type} (prog : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α)
    {Inst : Type} (inst : PMF Inst) (F : U.Attr → Inst → PMF (MPK S Wb J Pos × Ciphertext S Wb J Pos)) :
    gameV U half msgOf encMPK encCT KGi authB prog (fun x => inst.bind (F x)) =
      inst.bind fun i => gameV U half msgOf encMPK encCT KGi authB prog fun x => F x i := by
  unfold gameV
  have e : specV U half msgOf encMPK encCT KGi authB (fun x => inst.bind (F x)) =
      { specV U half msgOf encMPK encCT KGi authB (fun x => inst.bind (F x)) with
        setup := fun x => inst.bind fun i => (F x i).map (x, ·) } := by
    simp only [specV, PMF.map_bind]
  rw [e]
  exact Generic.runWith_bind_setup (specV U half msgOf encMPK encCT KGi authB fun x => inst.bind (F x))
    inst (fun x i => (F x i).map (x, ·)) prog

/-! ### The chain -/

variable (M : HelperMap S J) (w : ℕ) (χs χ χfl : PMF R) (attrOf : U.Attr → Pos → ℕ)

/-- **Theorem 2, the real half**: the real experiment (`hyb0`: `Setup`, `Enc`) is within
`δ₁ + ε_fl + δ_T` of the experiment on a real circular Ring-LWE instance through the reduction
`red`, where `ε_fl` is the flooding distance. -/
theorem chain_real {α : Type} (prog : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α)
    {εfl : ℝ≥0∞}
    (hflood : ∀ eb ∈ (iidLaw χ (BCol Wb S.τ)).support, ∀ zr : PrI S Pos → Wb → Bool,
      CloseTo ((floodLaw S Pos χfl).map (· + floodShift eb zr)) (floodLaw S Pos χfl) εfl) :
    CloseTo
      (gameV U half msgOf encMPK encCT KGi authB prog fun x => hyb0 M w half χs χ χfl (attrOf x))
      ((circReal S Wb J M χs χ).bind fun inst =>
        gameV U half msgOf encMPK encCT KGi authB prog fun x => red M w χfl (attrOf x) inst)
      (delta1 S Wb Pos + εfl + deltaT S Wb) := by
  have g01 := gameV_close U half msgOf encMPK encCT KGi authB prog
    (fun x => hybrid01_close (Wb := Wb) M w half χs χ χfl (attrOf x))
  have g12 := gameV_close U half msgOf encMPK encCT KGi authB prog
    (fun x => hybrid2_close (Wb := Wb) M w half χs χ χfl (attrOf x) hflood)
  have g23 := gameV_close U half msgOf encMPK encCT KGi authB prog
    (fun x => hybrid23_close (Wb := Wb) M w χs χ χfl (attrOf x))
  have e3 : gameV U half msgOf encMPK encCT KGi authB prog (fun x => hyb3 M w χs χ χfl (attrOf x)) =
      (circReal S Wb J M χs χ).bind fun inst =>
        gameV U half msgOf encMPK encCT KGi authB prog fun x => red M w χfl (attrOf x) inst := by
    rw [← gameV_bind]; congr 1; funext x; exact (reduction_real (Wb := Wb) M w χs χ χfl (attrOf x)).symm
  rw [← e3]
  exact (g01.trans g12).trans g23

/-- **Theorem 2, the ideal half**: the experiment on a uniform instance through `red` is within
`δ₅ + δ_T` of the ideal experiment (`idealView`: `Setup`'s public key, a uniform ciphertext). -/
theorem chain_ideal {α : Type} (prog : ProbOracleComp (fun _ : Fin 3 × List Bool => List Bool) α) :
    CloseTo
      ((circUnif S Wb J).bind fun inst =>
        gameV U half msgOf encMPK encCT KGi authB prog fun x => red M w χfl (attrOf x) inst)
      (gameV U half msgOf encMPK encCT KGi authB prog fun _ => idealView)
      (delta5 S Wb Pos + deltaT S Wb) := by
  have e4 : gameV U half msgOf encMPK encCT KGi authB prog (fun x => hyb4 M w χfl (attrOf x)) =
      (circUnif S Wb J).bind fun inst =>
        gameV U half msgOf encMPK encCT KGi authB prog fun x => red M w χfl (attrOf x) inst := by
    rw [← gameV_bind]; congr 1; funext x; exact (reduction_unif (Wb := Wb) M w χfl (attrOf x)).symm
  have g45 := gameV_close U half msgOf encMPK encCT KGi authB prog
    (fun x => (hyb4_eq_L (Wb := Wb) M w χfl (attrOf x)) ▸ hybrid45_close (Wb := Wb) M w χfl (attrOf x))
  have g56 := gameV_close U half msgOf encMPK encCT KGi authB prog
    (fun x => (hyb5_eq_final (Wb := Wb) M w χfl (attrOf x)).symm ▸
      (idealView_eq (S := S) (Wb := Wb) (J := J) (Pos := Pos)).symm ▸ hybrid56_close)
  rw [← e4]
  exact g45.trans g56

end AdvancedCryptography.ExpLUT
