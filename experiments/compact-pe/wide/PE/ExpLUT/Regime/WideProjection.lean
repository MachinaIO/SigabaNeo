import SigabaNeoStd.Lattices.CircularRingLWEInst

/-!
# Row projection for wide gadgets

The registry uses digit-major order with the helper index varying fastest.
Keep every plain sample and use binary digit `h * i` for wide digit `i`.
The bound allows unused high digits, including the exact fit `p.τ = h * τ`.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Bridge.Wide

open SigabaNeo SigabaNeo.Lattices Cslib Cslib.Probability
open CircularRingLWE

/-- Restrict an independent family to distinct indices by splitting off its complement. -/
theorem pi_restrict {I J X : Type} [Fintype I] [Fintype J] [Finite X]
    (d : PMF X) (f : J → I) (hf : Function.Injective f) :
    (PMF.pi fun _ : I => d).map (fun a => a ∘ f) = PMF.pi fun _ : J => d := by
  classical
  let C := {i : I // i ∉ Set.range f}
  let e : J ⊕ C ≃ I :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl C)).trans
      (Equiv.sumCompl (fun i : I => i ∈ Set.range f))
  have he : (fun a : I → X => a ∘ f) = (fun b : J ⊕ C → X => b ∘ Sum.inl) ∘
      (fun a : I → X => a ∘ e) := rfl
  rw [he, ← PMF.map_comp, pi_comp_equiv, ← PMF.bind_pure_comp, pi_sum_bind]
  simp only [Function.comp_def, Sum.elim_inl, PMF.bind_const]
  exact PMF.bind_pure _

theorem uniform_restrict {I J X : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] [Fintype X] [Nonempty X] (f : J → I) (hf : Function.Injective f) :
    (PMF.uniformOfFintype (I → X)).map (fun a => a ∘ f) = PMF.uniformOfFintype (J → X) := by
  rw [← PMF.pi_uniformOfFintype, ← PMF.pi_uniformOfFintype, pi_restrict _ _ hf]

variable (p : Params) (h τ : ℕ) (hh : 0 < h) (fit : h * τ ≤ p.τ)

/-- `p.τ` is the registry's binary length K. -/
abbrev Rows := Fin (p.base.m + τ * p.J.length)

/-- Convert one wide digit position to the binary position of its low bit. -/
def digit (hh : 0 < h) (fit : h * τ ≤ p.τ) (i : Fin τ) : Fin p.τ :=
  ⟨h * i.val, lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left i.isLt hh) fit⟩

theorem digit_injective : Function.Injective (digit p h τ hh fit) :=
  fun _ _ e => Fin.ext (Nat.mul_left_cancel hh (congrArg Fin.val e))

/-- Select the requested binary digit while retaining its helper. -/
def key (t : Fin (τ * p.J.length)) : Fin (p.τ * p.J.length) :=
  finProdFinEquiv (Prod.map (digit p h τ hh fit) id (finProdFinEquiv.symm t))

/-- Projection indices for the two arrays of a registry pair. -/
def row (r : Rows p τ) : Fin p.rows :=
  finSumFinEquiv (Sum.map id (key p h τ hh fit) (finSumFinEquiv.symm r))

theorem row_plain (a : Fin p.base.m) :
    row p h τ hh fit (Fin.castAdd (τ * p.J.length) a) = Fin.castAdd (p.τ * p.J.length) a := by
  unfold row
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem row_key (i : Fin τ) (j : Fin p.J.length) :
    row p h τ hh fit (Fin.natAdd p.base.m (finProdFinEquiv (i, j))) =
      Fin.natAdd p.base.m (finProdFinEquiv (digit p h τ hh fit i, j)) := by
  unfold row key
  rw [finSumFinEquiv_symm_apply_natAdd]
  simp only [Sum.map_inr, Equiv.symm_apply_apply]
  rfl

theorem row_injective : Function.Injective (row p h τ hh fit) := by
  have hd := digit_injective p h τ hh fit
  have hk : Function.Injective (key p h τ hh fit) :=
    finProdFinEquiv.injective.comp ((hd.prodMap Function.injective_id).comp
      finProdFinEquiv.symm.injective)
  exact finSumFinEquiv.injective.comp ((Function.injective_id.sumMap hk).comp
    finSumFinEquiv.symm.injective)

/-- Wide shift written in the multiplication order used by the PE reduction. -/
def shift (s : Ring p) (r : Rows p τ) : Ring p :=
  Fin.addCases (motive := fun _ => Ring p) (fun _ => 0) (fun t =>
    let ij := finProdFinEquiv.symm t
    aut p.base.N (p.J.get ij.2) s *
      algebraMap (ZMod p.base.q) (Ring p) (2 ^ (h * ij.1.val))) r

theorem shift_plain (s : Ring p) (a : Fin p.base.m) :
    shift p h τ s (Fin.castAdd (τ * p.J.length) a) = 0 := by
  rw [shift, Fin.addCases_left]

theorem shift_key (s : Ring p) (i : Fin τ) (j : Fin p.J.length) :
    shift p h τ s (Fin.natAdd p.base.m (finProdFinEquiv (i, j))) =
      aut p.base.N (p.J.get j) s * algebraMap (ZMod p.base.q) (Ring p) (2 ^ (h * i.val)) := by
  rw [shift, Fin.addCases_right, Equiv.symm_apply_apply]

theorem keyShiftRing_row (s : Ring p) (r : Rows p τ) :
    keyShiftRing p s (row p h τ hh fit r) = shift p h τ s r := by
  refine Fin.addCases (fun a => ?_) (fun t => ?_) r
  · rw [row_plain, shift_plain]
    unfold keyShiftRing keyShift
    rw [Fin.addCases_left]
    rfl
  · obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective t
    rw [row_key, shift_key]
    unfold keyShiftRing keyShift
    rw [Fin.addCases_right, Equiv.symm_apply_apply]
    apply Negacyclic.ext
    rw [mul_comm, ← Algebra.smul_def, Negacyclic.coeffs_smul]
    rfl

abbrev Pair := (Rows p τ → Ring p) × (Rows p τ → Ring p)
abbrev FullPair := (Fin p.rows → Ring p) × (Fin p.rows → Ring p)

/-- Keep matching rows in both halves of the challenge. -/
def project (v : FullPair p) : Pair p τ :=
  (v.1 ∘ row p h τ hh fit, v.2 ∘ row p h τ hh fit)

/-- The shared secret and each error retain their original registry laws. -/
def secretLaw : PMF (Ring p) := polyOf (ModuleLWE.coeffLaw p.base.q p.base.secret)

def errorLaw : PMF (Ring p) := polyOf (ModuleLWE.coeffLaw p.base.q p.base.error)

/-- Independent public rows and independent errors, with one common secret. -/
def realPair : PMF (Pair p τ) :=
  (secretLaw p).bind fun s =>
    (PMF.uniformOfFintype (Rows p τ → Ring p)).bind fun A =>
      (PMF.pi fun _ : Rows p τ => errorLaw p).map fun e =>
        (A, fun r => A r * s + e r - shift p h τ s r)

theorem project_real :
    (circRing p).map (project p h τ hh fit) = realPair p h τ := by
  unfold realPair circRing
  rw [PMF.map_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [PMF.map_bind, ← uniform_restrict (X := Ring p) _ (row_injective p h τ hh fit),
    PMF.bind_map]
  refine congrArg _ (funext fun A => ?_)
  rw [Function.comp_apply, ← pi_restrict (errorLaw p) _ (row_injective p h τ hh fit),
    PMF.map_comp, PMF.map_comp]
  simp only [Function.comp_def, project, keyShiftRing_row]
  rfl

theorem project_ideal :
    (PMF.uniformOfFintype (FullPair p)).map (project p h τ hh fit) =
      PMF.uniformOfFintype (Pair p τ) := by
  unfold FullPair Pair
  rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  rw [← uniform_restrict (X := Ring p) _ (row_injective p h τ hh fit), PMF.bind_map]
  refine congrArg _ (funext fun A => ?_)
  rw [Function.comp_apply, PMF.map_comp, PMF.map_comp]
  rfl

/-! ### From registry words to wide pairs -/

/-- Decode a full registry word before restricting rows. Only encoded pairs occur in
the two laws, so the default value off the image cannot affect a continuation. -/
def decode (w : List Bool) : Pair p τ :=
  project p h τ hh fit (Function.invFun (encodeRing : FullPair p → List Bool) w)

theorem decode_encode (v : FullPair p) :
    decode p h τ hh fit (encodeRing v) = project p h τ hh fit v := by
  unfold decode
  rw [Function.leftInverse_invFun encodeRing_injective v]

theorem realLaw_decode :
    (realLaw p).map (decode p h τ hh fit) = realPair p h τ := by
  rw [realLaw_eq_circRing, PMF.map_comp]
  simpa only [Function.comp_def, decode_encode] using project_real p h τ hh fit

theorem idealLaw_decode :
    (idealLaw p).map (decode p h τ hh fit) = PMF.uniformOfFintype (Pair p τ) := by
  rw [idealLaw_eq_uniform, PMF.map_comp]
  simpa only [Function.comp_def, decode_encode] using project_ideal p h τ hh fit

theorem realLaw_bind_decode {γ : Type} (F : Pair p τ → PMF γ) :
    (realLaw p).bind (fun w => F (decode p h τ hh fit w)) = (realPair p h τ).bind F := by
  rw [← realLaw_decode p h τ hh fit, PMF.bind_map]
  rfl

theorem idealLaw_bind_decode {γ : Type} (F : Pair p τ → PMF γ) :
    (idealLaw p).bind (fun w => F (decode p h τ hh fit w)) =
      (PMF.uniformOfFintype (Pair p τ)).bind F := by
  rw [← idealLaw_decode p h τ hh fit, PMF.bind_map]
  rfl

end AdvancedCryptography.ExpLUT.Bridge.Wide

end
