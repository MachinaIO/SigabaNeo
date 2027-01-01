import SigabaNeoStd.Lattices.Trapdoor.MP12.Gen
import SigabaNeoStd.Lattices.Algo.Rejection
import SigabaNeoStd.Lattices.Stat

/-!
# TrapGen on finite word tapes

An exhausted coefficient fails the whole invocation. The coins for the two blocks,
and for every coefficient in each block, are disjoint. One word is 64 unbiased bits.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open SigabaNeo.Lattices.NTT (Split)

open Cslib Cslib.Probability Algo.Rejection
open scoped ENNReal Cslib.Probability.PMF

variable {N m w q : ℕ}

section Draw
variable {ι : Type} [Fintype ι] [DecidableEq ι] [NeZero q]

/-- The rejected tail is the only excess mass over a uniform residue. -/
theorem closeTo_word (t : ℕ) :
    CloseTo (law (2^64) q t) ((PMF.uniformOfFintype (Fin q)).map some)
      (failure (2^64) q ^ t) := by
  rw [closeTo_iff_tsum_tsub_le, tsum_fintype, Fintype.sum_option, law_none]
  have h (z : Fin q) : law (2^64) q t (some z) ≤
      ((PMF.uniformOfFintype (Fin q)).map some) (some z) := by
    rw [PMF.map_apply_of_injective _ (Option.some_injective _), PMF.uniformOfFintype_apply,
      Fintype.card_fin]
    apply (ENNReal.mul_le_mul_iff_right (a := (q : ℝ≥0∞)) (by simp [NeZero.ne q]) (by simp)).mp
    rw [ENNReal.mul_inv_cancel (by simp [NeZero.ne q]) (by simp)]
    have h1 := (law (2^64) q t).tsum_coe
    rw [tsum_fintype, Fintype.sum_option] at h1
    rw [← h1]
    refine le_add_left ?_
    simp only [law_some, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_rfl
  simp only [fun z ↦ tsub_eq_zero_of_le (h z), Finset.sum_const_zero, add_zero, tsub_le_self]

/-- Successful words are kept only if every position succeeded. -/
def collect {α : Type} (v : ι → Option α) : Option (ι → α) :=
  if h : ∀ i, (v i).isSome then some fun i ↦ (v i).get (h i) else none

omit [DecidableEq ι] in
@[simp] theorem collect_some {α : Type} (v : ι → α) :
    collect (fun i ↦ some (v i)) = some v := by simp [collect]

abbrev Words (ι : Type) (t : ℕ) := ι → Fin t → Fin (2^64)

def draw {α : Type} (e : (ι → Fin q) ≃ α) {t : ℕ} (r : Words ι t) : Option α :=
  (collect fun i ↦ first (2^64) q t (r i)).map e

theorem closeTo_draw {α : Type} [Fintype α] [Nonempty α] (e : (ι → Fin q) ≃ α) (t : ℕ) :
    CloseTo ((PMF.uniformOfFintype (Words ι t)).map (draw e))
      ((PMF.uniformOfFintype α).map some) (Fintype.card ι * failure (2^64) q ^ t) := by
  have h := (closeTo_pi (fun _ : ι ↦ law (2^64) q t)
    (fun _ ↦ (PMF.uniformOfFintype (Fin q)).map some)
    (ε := fun _ ↦ failure (2^64) q ^ t) (fun _ ↦ closeTo_word _)).map
      (fun v ↦ (collect v).map e)
  simp only [law, PMF.pi_map, PMF.pi_uniformOfFintype, PMF.map_comp, Function.comp_def,
    collect_some, Option.map_some, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  exact h

end Draw

variable [Fact q.Prime]

def leftEquiv (N m q : ℕ) [NeZero q] : (Fin m × Fin N → Fin q) ≃ Left N m q :=
  (Equiv.curry _ _ _).trans <| Equiv.piCongrRight fun _ ↦
    (Equiv.piCongrRight fun _ ↦ (ZMod.finEquiv q).toEquiv).trans Negacyclic.coeffsEquiv.symm

def codeEquiv (N m w d : ℕ) : (Fin w × Fin m × Fin N → Fin d) ≃ (Fin w → Code N m d) :=
  (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ ↦ Equiv.curry _ _ _)

abbrev KeyTape (N m w ta tt : ℕ) :=
  Words (Fin m × Fin N) ta × Words (Fin w × Fin m × Fin N) tt

def trapGenWords {ta tt : ℕ} (η : ℕ) (g : Fin w → Negacyclic (ZMod q) N)
    (r : KeyTape N m w ta tt) : Option (Row N m w q × Trap N m w) := do
  let a ← draw (leftEquiv N m q) r.1
  let x ← draw (codeEquiv N m w (2 * η + 1)) r.2
  return trapGen η g a x

noncomputable def drawError (N m w q η ta tt : ℕ) [NeZero q] : ℝ≥0∞ :=
  ↑(m * N) * failure (2^64) q ^ ta + ↑(w * (m * N)) * failure (2^64) (2 * η + 1) ^ tt

/-- Joint law including the secret and the failure status, before applying regularity. -/
theorem closeTo_trapGenWords (m η ta tt : ℕ) (g : Fin w → Negacyclic (ZMod q) N) :
    CloseTo ((PMF.uniformOfFintype (KeyTape N m w ta tt)).map (trapGenWords η g))
      ((gen m η g).map some) (drawError N m w q η ta tt) := by
  let combine (a : Option (Left N m q)) (x : Option (Fin w → Code N m (2 * η + 1))) := do
    let b ← a
    let y ← x
    return trapGen η g b y
  have h := (closeTo_draw (leftEquiv N m q) ta).bind (f := fun a ↦
      ((PMF.uniformOfFintype (Words _ tt)).map (draw (codeEquiv N m w (2 * η + 1)))).map
      (combine a))
    (g := fun a ↦ ((PMF.uniformOfFintype _).map some).map (combine a))
    (fun a _ ↦ (closeTo_draw (codeEquiv N m w (2 * η + 1)) tt).map (combine a))
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def, Fintype.card_prod, Fintype.card_fin]
    at h
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind, gen, PMF.map_bind]
  simp only [PMF.map_comp]
  exact h

theorem public_closeTo_uniform [NeZero N] (r : Split N q) (m ta tt : ℕ)
    {η : ℕ} (h : 2 * η < q) (g : Fin w → Negacyclic (ZMod q) N) :
    CloseTo (((PMF.uniformOfFintype (KeyTape N m w ta tt)).map (trapGenWords η g)).map
      (Option.map Prod.fst)) ((PMF.uniformOfFintype (Row N m w q)).map some)
      (drawError N m w q η ta tt + ENNReal.ofReal (genError N m w q (2 * η + 1))) := by
  have ha := (closeTo_trapGenWords m η ta tt g).map (Option.map Prod.fst)
  have hb := (closeTo_gen r m h g).map some
  rw [PMF.map_comp (p := gen m η g)] at ha hb
  exact ha.trans hb

omit [Fact q.Prime] in
theorem drawError_eq (N m w η ta tt : ℕ) [NeZero q] :
    drawError N m w q η ta tt = ENNReal.ofReal
      (((m * N : ℕ) : ℝ) * (((2 ^ 64 % q : ℕ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ)) ^ ta +
        ((w * (m * N) : ℕ) : ℝ) *
          (((2 ^ 64 % (2 * η + 1) : ℕ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ)) ^ tt) := by
  rw [drawError, failure_eq, failure_eq, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end SigabaNeo.Lattices.Trapdoor.MP12
