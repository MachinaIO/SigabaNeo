import PE.ExpLUT.CorrectLaws
import PE.ExpLUT.Spec
import PE.GrowingBranchingPE

/-!
# Correctness of the ExpLUT submission

`correct` proves the requirement `correctness` of the problem `GrowingBranchingPE`
(`Pr[DecryptionError] ≤ 1 / growth(2^κ)`) for any submission whose circuit is `explut` and which uses
no oracle, in the form the proof field of `sigaba submission` takes (`Proves u .correctness`), from
the run laws of the circuit (`PE.ExpLUT.Spec`): `SetupSpec`, `KeyGenSpec`, `EncSpec` and `DecSpec`.
The other specifications are not needed: the inputs of `keyGen`, `enc` and `dec` in the game are
always well formed (words of outputs of `setup` and `enc`, table words), and at `κ = 0` the bound
`1` holds for any implementation.

* `setupLawU_supp`: every output of the circuit's `setup` (uniform-ish ring elements) is an output of
  the scheme's `Setup` (`setupLaw`), which is all `fail_le_of_supp` needs;
* `claws_of_specs`: the specifications give the laws `CLaws` at every positive index;
* `correctness`: the requirement for every family of implementations whose programs are those of
  `explut`.

`KeyGenSpec` is one try of box rejection (`keyGenLaw`, the zero key on an abort), which is the key
of the correctness experiment `corrExp` of `PE.ExpLUT.Bounds.Correct`; an abort counts as a failure
there.
-/

namespace AdvancedCryptography.ExpLUT.Correct

open SigabaNeo.Primitives

open SigabaNeo SigabaNeo.DSL Cslib Cslib.Probability AdvancedCryptography.PE
open AdvancedCryptography.PE.BranchingProgram AdvancedCryptography.PE.BranchingProgram.Growing Dim Samplers Predicate Bounds Arch

/-- **The circuit's `setup` outputs outputs of the scheme's `Setup`**, whatever law `U` its "uniform"
ring elements have. -/
theorem setupLawU_supp (D : Dims) (κ : ℕ) (U χT : PMF (Rg D)) :
    ∀ v ∈ (setupLawU D κ U χT).support,
      v ∈ (setupLaw (setting D) (Wb D) (Jh D) (Pos κ) χT).support := by
  intro v hv
  rw [setupLawU, _root_.PMF.mem_support_map_iff] at hv
  obtain ⟨r, hr, rfl⟩ := hv
  apply setup_mem_support_setupLaw
  simp only [setupCoinsLawU, _root_.PMF.mem_support_bind_iff,
    _root_.PMF.mem_support_map_iff] at hr
  obtain ⟨Abar, -, T, hT, B2, -, H, -, a, -, A0, -, Ain, -, Aaut, -, d, -, rfl⟩ := hr
  intro w c
  exact (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp
    ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hT w) c

/-- The programs of an implementation are those of `explut`. -/
def IsExplut (impl : ℕ → AImpl) : Prop :=
  ∀ κ a, (impl κ).program a = prog κ (PredicateEncryption.sig a).name

theorem pwOf_eq (κ : ℕ) : pwOf κ = given κ := rfl

/-- An algorithm of an implementation of `explut`, on the words of its inputs. -/
theorem run_explut {impl : ℕ → AImpl} (himpl : IsExplut impl) (κ : ℕ) (a : PredicateEncryption.Alg)
    (xs : List Bits) :
    (impl κ).run a (pwOf κ) xs =
      ((prog κ (PredicateEncryption.sig a).name).run (encodeTuple (given κ :: xs))).map
        (decodeTuple (PredicateEncryption.sig a).outputs.length) := by
  unfold Impl.run
  rw [himpl]
  rfl

/-- Decoding the encoded output tuples of a law. -/
theorem map_decode {α : Type} {n : ℕ} (p : PMF α) (f : α → List Bits)
    (hf : ∀ a, (f a).length = n) :
    (p.map fun a => encodeTuple (f a)).map (decodeTuple n) = p.map f := by
  rw [_root_.PMF.map_comp]
  refine congrArg (fun g => _root_.PMF.map g p) (funext fun a => ?_)
  show decodeTuple n (encodeTuple (f a)) = f a
  rw [← hf a]
  exact decodeTuple_encodeTuple (f a)

/-- **The laws at every positive index from the specifications.** -/
theorem claws_of_specs {impl : ℕ → AImpl} (himpl : IsExplut impl) (hs : SetupSpec)
    (hk : KeyGenSpec) (he : EncSpec) (hd : DecSpec) (t : ℕ) :
    CLaws Growing.width_pos (impl (t + 1)) t
      (setupLawU (Dk (t + 1)) (t + 1) (unifRingLaw (Dk (t + 1))) (χT Sw (t + 1))) := by
  refine ⟨setupLawU_supp _ _ _ _, ?_, ?_, ?_, ?_⟩
  · unfold SetupOK
    rw [run_explut himpl, show (PredicateEncryption.sig PredicateEncryption.Alg.setup).name =
      "setup" from rfl, hs]
    refine (map_decode (n := 2) (setupLawU (Dk (t + 1)) (t + 1) (unifRingLaw (Dk (t + 1)))
      (χT Sw (t + 1))) (fun v => [mpkWord (Dk (t + 1)) v.1, mskWord (Dk (t + 1)) v.2])
      fun _ => rfl).trans ?_
    set_option maxRecDepth 200000 in rfl
  · intro msk F
    rw [run_explut himpl, show (PredicateEncryption.sig PredicateEncryption.Alg.keyGen).name =
      "keyGen" from rfl, hk]
    exact (map_decode (n := 1) _ (fun k => [skWord (Dk (t + 1)) msk.mpk k]) fun _ => rfl).trans rfl
  · intro mpk x μ
    rw [run_explut himpl, show (PredicateEncryption.sig PredicateEncryption.Alg.enc).name =
      "enc" from rfl, he]
    exact (map_decode (n := 1) _ (fun c => [ctWord (Dk (t + 1)) c]) fun _ => rfl).trans rfl
  · intro mpk k F ct
    rw [run_explut himpl, show (PredicateEncryption.sig PredicateEncryption.Alg.dec).name =
      "dec" from rfl, hd t mpk k F ct, _root_.PMF.pure_map]
    exact (congrArg _root_.PMF.pure (decodeTuple_encodeTuple [_])).trans rfl

/-- **The requirement `correctness`** of `GrowingBranchingPE` for every family of implementations
whose programs are those of `explut`, from the run laws of `setup`, `keyGen`, `enc` and `dec`. -/
theorem correctness {impl : ℕ → AImpl} (himpl : IsExplut impl) (hs : SetupSpec)
    (hk : KeyGenSpec) (he : EncSpec) (hd : DecSpec) (I : ℕ → OracleImpl (Oracle.join []).ops) :
    GrowingBranchingPE.prop PredicateEncryption.Req.correctness (Oracle.join []) impl I :=
  correctness_of_laws Growing.width_pos impl
    (fun t => ⟨_, claws_of_specs himpl hs hk he hd t⟩) _ I

/-- **The requirement `correctness`** of a submission whose circuit is `explut` and which uses no
oracle, as the proof field of `sigaba submission` takes it:
`correctness := correct _ rfl rfl setupSpec keyGenSpec encSpec decSpec`. -/
theorem correct {R : Registry} (u : Submission GrowingBranchingPE R) (hg : u.circuit = explut)
    (hu : u.uses = []) (hs : SetupSpec) (hk : KeyGenSpec) (he : EncSpec) (hd : DecSpec) :
    Proves u PredicateEncryption.Req.correctness := by
  obtain ⟨us, gr, dp, paper, controllers⟩ := u
  simp only at hg hu
  subst hg hu
  intro h _ I _
  exact correctness (impl := Submission.impl ⟨[], explut, dp, paper, controllers⟩ h) (fun _ _ => rfl) hs hk he hd I

end AdvancedCryptography.ExpLUT.Correct
