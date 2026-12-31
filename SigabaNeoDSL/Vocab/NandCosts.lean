import SigabaNeo.Trusted.Submission

/-!
# NAND cost certificates for circuit submissions

Some circuits use an opaque public width or a rounded dimension such as
`2 ^ ⌈log₂ (κ+1)⌉`. A rate alone would discard these distinctions. A shared
parameter environment supplies the actual functions and proves a two-sided
growth estimate for each name. Rankings fix this environment across entries.
-/

namespace SigabaNeo.Circuit

structure NandParameters where
  rates : List (String × Rate)
  value : ℕ → String → ℕ
  sound : ∀ p ∈ rates, IsTheta (fun k => value k p.1) p.2

def NandParameters.empty : NandParameters :=
  ⟨[], fun _ _ => 0, by simp⟩

end SigabaNeo.Circuit

namespace SigabaNeo
open Circuit Filter

/-- Each row must identify a unique algorithm and give its actual cost on a tail.
Names are checked on that same tail because fixed signatures may depend on κ. -/
def Circuit.HasNandCosts (names : ℕ → List String) (work : String → ℕ → ℕ)
    (rows : List (String × Size)) (params : NandParameters := .empty) : Prop :=
  ∀ row ∈ rows, ∀ᶠ k in atTop,
    (names k).count row.1 = 1 ∧ work row.1 k = row.2.eval k (params.value k)

/-- Assemble one checked formula and its proof per implementation algorithm. -/
theorem Circuit.HasNandCosts.cons {names : List String} {work : String → ℕ → ℕ}
    {rows : List (String × Size)} {params : NandParameters} {name : String} {e : Size}
    (unique : names.count name = 1)
    (cost : ∀ᶠ k in atTop, work name k = e.eval k (params.value k))
    (rest : HasNandCosts (fun _ ↦ names) work rows params) :
    HasNandCosts (fun _ ↦ names) work ((name, e) :: rows) params :=
  List.forall_mem_cons.mpr ⟨cost.mono fun _ h ↦ ⟨unique, h⟩, rest⟩

/-- A single algorithm whose schedule is known at every index. -/
theorem Circuit.HasNandCosts.single {names : ℕ → List String} {work : String → ℕ → ℕ}
    {params : NandParameters} {name : String} {e : Size}
    (unique : ∀ k, (names k).count name = 1)
    (cost : ∀ k, work name k = e.eval k (params.value k)) :
    HasNandCosts names work [(name, e)] params := by
  intro row hr
  obtain rfl := List.mem_singleton.mp hr
  exact Eventually.of_forall fun k ↦ ⟨unique k, cost k⟩

variable {P : Primitive} {R : Registry}

/-- This projects the submitted network, including custom compilation choices. -/
def Submission.nandWork (u : Submission P R) (name : String) (k : ℕ) :=
  (u.network k name).work

/-- Certify all submitted algorithms, including helpers. Row order is independent
of the priority chosen for a particular comparison. -/
def Submission.HasNandCosts (u : Submission P R) (rows : List (String × Size))
    (params : NandParameters := .empty) : Prop :=
  (rows.map Prod.fst).Perm (u.circuit.algorithms.map Algorithm.name) ∧
    Circuit.HasNandCosts (fun _ ↦ u.circuit.algorithms.map Algorithm.name) u.nandWork rows params

end SigabaNeo
