import PE.ExpLUT.Spec
import PE.Utils.Game.AttributeHiding
import CslibFrontier.Probability.PMF.Uniform

/-! Run equations and setup support shared by correctness and attribute hiding. -/

namespace AdvancedCryptography.ExpLUT.Arch

open AdvancedCryptography.PE.Game

open SigabaNeo.Primitives
open SigabaNeo SigabaNeo.DSL Cslib Cslib.Probability AdvancedCryptography.PE
open Dim Samplers

/-- The programs of an implementation are those of `explut`. -/
def IsExplut (impl : ℕ → AImpl) : Prop :=
  ∀ κ a, (impl κ).program a = prog κ (PredicateEncryption.sig a).name

/-- An algorithm of an implementation of `explut`, on the words of its inputs. -/
theorem run_explut {impl : ℕ → AImpl} (himpl : IsExplut impl) (κ : ℕ) (a : PredicateEncryption.Alg)
    (xs : List Bits) :
    (impl κ).run a (pwOf κ) xs =
      ((prog κ (PredicateEncryption.sig a).name).run (encodeTuple (given κ :: xs))).map
        (decodeTuple (PredicateEncryption.sig a).outputs.length) := by
  unfold Impl.run
  rw [himpl]
  rfl

/-- `setup r` is an output of `setupLaw` when the trapdoor entries of `r` are in the support of
`χT`. -/
theorem setup_mem_support {R : Type} [CommRing R] [Fintype R] {St : Setting R}
    {Wb J Pos : Type} [Fintype Wb] [DecidableEq Wb] [Fintype J] [DecidableEq J] [Fintype Pos]
    [DecidableEq Pos] (χT : PMF R) (r : SetupCoins St Wb J Pos)
    (hT : ∀ w c, r.T w c ∈ χT.support) : setup r ∈ (setupLaw St Wb J Pos χT).support := by
  rw [setupLaw, _root_.PMF.mem_support_map_iff]
  refine ⟨r, ?_, rfl⟩
  obtain ⟨Abar, T, B2, H, a, A0, Ain, Aaut, d⟩ := r
  simp only [setupCoinsLaw, _root_.PMF.mem_support_bind_iff, _root_.PMF.mem_support_map_iff]
  have hu {α : Type} [Fintype α] [Nonempty α] (x : α) :
      x ∈ (Cslib.Probability.PMF.uniformOfFintype α).support :=
    Cslib.Probability.PMF.mem_support_uniformOfFintype x
  refine ⟨Abar, hu _, T, ?_, B2, hu _, H, hu _, a, hu _, A0, hu _, Ain, hu _, Aaut, hu _, d, hu _,
    rfl⟩
  exact (Cslib.Probability.PMF.mem_support_pi_iff _ _).mpr fun w =>
    (Cslib.Probability.PMF.mem_support_pi_iff _ _).mpr fun c => hT w c

/-- **The circuit's `setup` outputs outputs of the scheme's `Setup`**, whatever law `U` its "uniform"
ring elements have. -/
theorem setupLawU_supp (D : Dims) (κ : ℕ) (U χT : PMF (Rg D)) :
    ∀ v ∈ (setupLawU D κ U χT).support,
      v ∈ (setupLaw (setting D) (Wb D) (Jh D) (Pos κ) χT).support := by
  intro v hv
  rw [setupLawU, _root_.PMF.mem_support_map_iff] at hv
  obtain ⟨r, hr, rfl⟩ := hv
  apply setup_mem_support
  simp only [setupCoinsLawU, _root_.PMF.mem_support_bind_iff,
    _root_.PMF.mem_support_map_iff] at hr
  obtain ⟨Abar, -, T, hT, B2, -, H, -, a, -, A0, -, Ain, -, Aaut, -, d, -, rfl⟩ := hr
  intro w c
  exact (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp
    ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hT w) c

end AdvancedCryptography.ExpLUT.Arch
