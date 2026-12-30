import SigabaNeoStd.Circuit.Asymptotic
import SigabaNeoDSL.Syntax.Size
import SigabaNeoStd.Circuit.Examples.FixedSubmission
import SigabaNeoDSL.Tests.Submission.Immediate
import SigabaNeoStd.Tests.Submission.CheckedIdle

/-! Certified comparison of actual cost functions, including subexponential ones. -/

open SigabaNeo SigabaNeo.Circuit Filter
open SigabaNeo.Size (kappa logK pow2 nthRoot)

namespace CostTests

private def half : Size := nthRoot 2 kappa
private def twoThirds : Size := nthRoot 3 (kappa ^ 2)
private def quasi : Size := pow2 (logK ^ 2)

/- A single resource expression supports exact evaluation, exact eventual
comparison and comparison with asymptotic resource bounds. -/
#guard (kappa ^ 2 + 7).evalNat 128 == some 16391
#guard (Size.var "m" + kappa).evalNat 128 == none
#guard ((Size.var "m" + kappa).subst1 "m" 4).evalNat 128 == some 132
example (κ : ℕ) (env : String → ℕ) : Size.eval κ env "x" = env "x" := rfl
example (κ : ℕ) (env : String → ℕ) : Size.eval κ env (1 + 1) = 2 := rfl
example {e : Size} (h : e.evalNat 128 = some 100) (env : String → ℕ) :
    e.eval 128 env = 100 := Size.evalNat_sound h env

#guard (kappa ^ 2).compareGrowth (3 * kappa ^ 2) == some .eq
#guard (kappa ^ 2).compareAsymptotic (3 * kappa ^ 2) == some .lt
#guard (kappa ^ 2 * logK ^ 7).compareGrowth (growth(κ ^ 2)) == some .eq
#guard (pow2 (2 * half + 3) * kappa).compareGrowth (growth(2 ^ (2 * κ ^ (1/2)))) == some .eq
#guard (growth(2 ^ (κ ^ (2/3)))).compareGrowth (pow2 half) == some .gt
#guard (pow2 (2 * half + twoThirds)).compareGrowth (pow2 twoThirds) == some .eq
#guard (quasi ^ 3).compareGrowth (growth(2 ^ (3 * log κ ^ 2))) == some .eq
#guard (growth(2 ^ (κ * log κ ^ (-1)))).compareGrowth (growth(2 ^ κ)) == some .lt
#guard Size.linearExponent.compareGrowth (pow2 kappa) == some .eq
#guard (0 : Size).toBound?.isNone
#guard (Size.const 1000).toBound?.isNone
#guard (logK ^ 4).toBound?.isNone
#guard (Size.var "m").toBound?.isNone
#guard (pow2 logK).compareGrowth kappa == none

example : kappa.directOrder = some ⟨1, 0⟩ := rfl
example : (pow2 half).compareAsymptotic (pow2 kappa) = some .lt := by decide +kernel
example : (pow2 half).toBound? = some (growth(2 ^ (κ ^ (1/2)))) := by decide +kernel
example : ∀ᶠ k in atTop, (pow2 half).evalK k < (pow2 twoThirds).evalK k :=
  Size.compareGrowth_lt (by decide +kernel)

/- No evaluation of the exponential at a particular index is needed. -/
#guard (pow2 (1000 * half)).compareAsymptotic (pow2 twoThirds) == some .lt
#guard (pow2 (nthRoot 4 (kappa ^ 3))).compareAsymptotic (pow2 twoThirds) == some .gt
#guard (pow2 (nthRoot 4 (kappa ^ 2))).compareAsymptotic (pow2 half) == some .eq
#guard (pow2 (half + twoThirds)).compareAsymptotic (pow2 twoThirds * pow2 half) == some .eq
#guard (pow2 (2 * twoThirds + 5 * half)).compareAsymptotic (pow2 (3 * twoThirds)) == some .lt
#guard (pow2 (half + 4)).compareAsymptotic (16 * pow2 half) == some .eq
#guard (pow2 (3 * logK * logK)).compareAsymptotic (quasi ^ 3) == some .eq
#guard (pow2 (3 * kappa * kappa)).compareAsymptotic (pow2 (kappa ^ 2) ^ 3) == some .eq
#guard (pow2 kappa).compareAsymptotic (pow2 twoThirds) == some .gt
#guard (quasi ^ 3).compareAsymptotic (pow2 (nthRoot 101 kappa)) == some .lt
#guard (kappa ^ 20).compareAsymptotic quasi == some .lt
#guard (logK ^ 34).compareAsymptotic kappa == some .lt
#guard (Size.const (10 ^ 400) * kappa).compareAsymptotic (kappa * logK) == some .lt

/- Common prefixes cancel. Coefficients still precede all lower terms. -/
#guard ((kappa + 1) ^ 3).compareAsymptotic
  (kappa ^ 3 + 3 * kappa ^ 2 + 3 * kappa + 1) == some .eq
#guard (pow2 half + kappa * 20 + 1).compareAsymptotic (pow2 half + kappa * 21) == some .lt
#guard (pow2 half + 1).compareAsymptotic (pow2 half) == some .gt
#guard (0 * pow2 half).compareAsymptotic 0 == some .eq
#guard (0 : Size).compareAsymptotic 1 == some .lt

/- Reject unsupported syntax. In particular the ratio of 2^L to kappa oscillates. -/
#guard (pow2 logK).asymptoticKey.isNone
#guard (Size.clog2 kappa).asymptoticKey.isNone
#guard (Size.var "other").asymptoticKey.isNone
#guard half.asymptoticKey.isNone
#guard (pow2 (nthRoot 2 (2 * kappa))).asymptoticKey.isNone
#guard (pow2 (kappa * logK)).compareAsymptotic kappa == none

private def rows : List (String × Size) := [("first", kappa), ("second", pow2 half)]
#guard ((asymptoticCosts rows (some ["second", "first"])).map (List.map Prod.fst)) ==
  some ["second", "first"]
#guard (asymptoticCosts [] none).isNone
#guard (asymptoticCosts rows (some [])).isNone
#guard (asymptoticCosts rows (some ["unknown"])).isNone
#guard (asymptoticCosts rows (some ["first", "first"])).isNone
#guard (asymptoticCosts (rows ++ rows) none).isNone
#guard (asymptoticCosts [("bad", half)] none).isNone
#guard (asymptoticCosts (("bad", half) :: rows) (some ["second"])).isSome

/- Public dimensions with the same rate may have different rounding. -/
private def dims : NandParameters where
  rates := [("a", ⟨1, 0⟩), ("b", ⟨1, 0⟩)]
  value := fun k name => if name = "a" then 2 ^ Nat.clog 2 k else k
  sound := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact IsTheta.kappa.two_pow_clog
    · exact IsTheta.kappa

private def a : Size := .var "a"
private def b : Size := .var "b"

private def compareDims (x y : Size) : Option Ordering := do
  Asymptotic.Key.compare? (← Asymptotic.Key.normalize dims.rates x)
    (← Asymptotic.Key.normalize dims.rates y)

#guard compareDims (2 * a) (a + a) == some .eq
#guard compareDims (2 * a + 12345) (3 * a) == some .lt
#guard compareDims (a + b) a == some .gt
#guard compareDims (a + b) (2 * a) == none
#guard compareDims (2 * a) (a + b) == none
#guard compareDims (a ^ 2 + 24) (a ^ 2 + 25) == some .lt
#guard compareDims (a * kappa + b) (a * kappa + a) == none
#guard compareDims (a * logK) (kappa ^ 2) == some .lt
#guard compareDims (a * pow2 half) (b ^ 100) == some .gt
#guard compareDims (Size.var "missing") a == none
#guard (asymptoticCosts rows none (dims.rates ++ dims.rates)).isNone
#guard (asymptoticCosts rows none [("", ⟨1, 0⟩)]).isNone

private def orderDims (xs : List (Size × ℕ)) : Option (List ℕ) := do
  let keys ← xs.mapM fun (x, n) => do
    return ([← Asymptotic.Key.normalize dims.rates x], n)
  certifiedOrder keys

#guard orderDims [(2 * a, 1), (a + b, 2)] == none
#guard orderDims [(a + b, 2), (a, 1), (a, 4), (kappa ^ 2, 3)] == some [1, 4, 2, 3]

private theorem dimCost (e : Size) : HasNandCosts (fun _ => ["X"])
    (fun _ k => e.eval k (dims.value k)) [("X", e)] dims := by
  intro row h
  obtain rfl := List.mem_singleton.mp h
  exact Eventually.of_forall fun _ => ⟨rfl, rfl⟩

example {x y : Size} {o : Ordering} (h : compareDims x y = some o) :
    Asymptotic.Verdict (fun k => x.eval k (dims.value k))
      (fun k => y.eval k (dims.value k)) o := by
  cases hu : Asymptotic.Key.normalize dims.rates x with
  | none => simp [compareDims, hu] at h
  | some u =>
    cases hv : Asymptotic.Key.normalize dims.rates y with
    | none => simp [compareDims, hu, hv] at h
    | some v =>
      simp [compareDims, hu, hv] at h
      exact (dimCost x).compareKey (dimCost y) (List.mem_singleton_self _) (List.mem_singleton_self _)
        hu hv h

/- The whole finite prefix may use an arbitrary implementation. -/
private def specialized (m : ℕ) (g : ℕ → ℕ) (e : Size) (k : ℕ) :=
  if k < m then g k else e.evalK k

private theorem tail (m : ℕ) (g : ℕ → ℕ) (e : Size) :
    specialized m g e =ᶠ[atTop] e.evalK := by
  filter_upwards [eventually_ge_atTop m] with k hk
  exact ite_eq_right hk.not_gt

example (m : ℕ) (g : ℕ → ℕ) {xs ys : Asymptotic.Normal} {e f : Size}
    (hx : e.asymptoticKey = some xs) (hy : f.asymptoticKey = some ys)
    (h : specialized m g e =ᶠ[atTop] f.evalK) : xs = ys :=
  (Size.asymptoticKey_eq_iff (tail m g e) EventuallyEq.rfl hx hy).mpr h

example (m : ℕ) (g : ℕ → ℕ) {e f : Size} (h : e.compareAsymptotic f = some .lt) :
    Asymptotic.Improves (specialized m g e) f.evalK :=
  (Size.compareAsymptotic_sound (tail m g e) EventuallyEq.rfl h).2

example : Fixed.Example.demo.data.HasNandCosts [("Mix", 18 * kappa + 19)] :=
  Fixed.Example.demo.nandCosts

example (m : ℕ) (g : ℕ → ℕ) :
    CostLe (specialized m g (pow2 half)) (growth(2 ^ (κ ^ (1/2)))) :=
  Size.costLe_of_toBound? (tail m g _) (by decide +kernel)

example : CostLe (Fixed.Example.demo.data.nandWork "Mix") (growth(κ ^ 1)) := by
  apply Fixed.Example.demo.nandCosts.costLe (e := 18 * kappa + 19) (by simp)
  decide +kernel

/- Use two verified circuits for the same source. One installs a single
NAND, the other none. Even a very long cheap prefix must tie the former. -/
open SigabaNeo.Tests.Submission

private noncomputable def cheaperPrefix (m : ℕ) : Submission Fast Fast.registry :=
  { CheckedIdle.data with circuits := fun g k n ↦
      if k < m then Immediate.data.circuits g k n else CheckedIdle.data.circuits g k n }

example (m : ℕ) : Submission.Goal Fast Fast.assumptions (cheaperPrefix m) := by
  refine ⟨⟨⟨CheckedIdle.1.1.1, CheckedIdle.1.1.2.1, ?_⟩, CheckedIdle.1.2⟩, CheckedIdle.2⟩
  intro k n
  simp only [Submission.network, cheaperPrefix]
  split
  · exact Immediate.1.1.2.2 k n
  · exact CheckedIdle.1.1.2.2 k n

private theorem prefix_cost (m : ℕ) : (cheaperPrefix m).HasNandCosts [("Echo", 1)] := by
  refine ⟨.refl _, ?_⟩
  intro row hr
  obtain rfl := List.mem_singleton.mp hr
  filter_upwards [eventually_ge_atTop m] with k hk
  refine ⟨rfl, ?_⟩
  simp only [Submission.nandWork, Submission.network, cheaperPrefix, ite_eq_right hk.not_gt]
  rfl

example : (cheaperPrefix 256).nandWork "Echo" 128 = 0 := rfl
example : CheckedIdle.data.nandWork "Echo" 128 = 1 := rfl

example (m : ℕ) :
    (cheaperPrefix m).score ⟨_, prefix_cost m⟩ ["Echo"] =
      CheckedIdle.data.score ⟨_, CheckedIdle.nandCosts⟩ ["Echo"] := rfl

end CostTests
