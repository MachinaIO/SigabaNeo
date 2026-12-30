import SigabaNeo.Standings
import SigabaNeo.Trusted.Fixed.Submission
import SigabaNeoStd.Circuit.Asymptotic.Bound
import SigabaNeoStd.Circuit.Asymptotic.Compare

/-!
# Asymptotic scores for submitted NAND circuits

A submission proves one statement about its own physical gate counts, with a row
for each algorithm it wants to enter. Problem acceptance and premise eligibility
are unchanged. No score depends on a reference implementation or a sample index.
-/

namespace SigabaNeo
open Circuit Filter

/-- Each row must identify a unique algorithm and give its actual cost on a tail.
Names are checked on that same tail because fixed signatures may depend on κ. -/
def Circuit.HasNandCosts (names : ℕ → List String) (work : String → ℕ → ℕ)
    (rows : List (String × Size)) (params : NandParameters := .empty) : Prop :=
  ∀ row ∈ rows, ∀ᶠ k in atTop,
    (names k).count row.1 = 1 ∧ work row.1 k = row.2.eval k (params.value k)

/-- A named row also supplies a leading cost bound whenever projection succeeds. -/
theorem Circuit.HasNandCosts.costLe {names : ℕ → List String} {work : String → ℕ → ℕ}
    {rows : List (String × Size)} (h : HasNandCosts names work rows)
    {name : String} {e : Size} {t : Size .bound}
    (hr : (name, e) ∈ rows) (ht : e.toBound? = some t) : CostLe (work name) t :=
  Size.costLe_of_toBound? ((h _ hr).mono fun _ hk ↦ hk.2) ht

theorem Circuit.HasNandCosts.compare {names names' : ℕ → List String}
    {work work' : String → ℕ → ℕ} {xs ys : List (String × Size)}
    (hx : HasNandCosts names work xs) (hy : HasNandCosts names' work' ys)
    {name : String} {a b : Size} (ha : (name, a) ∈ xs) (hb : (name, b) ∈ ys)
    {o : Ordering} (h : a.compareAsymptotic b = some o) :
    Asymptotic.Verdict (work name) (work' name) o :=
  Size.compareAsymptotic_sound ((hx _ ha).mono fun _ hk ↦ hk.2)
    ((hy _ hb).mono fun _ hk ↦ hk.2) h

variable {P : Primitive} {R : Registry}

/-- This projects the submitted network, including custom compilation choices. -/
def Submission.nandWork (u : Submission P R) (name : String) (k : ℕ) :=
  (u.network k name).work

abbrev Submission.HasNandCosts (u : Submission P R) (rows : List (String × Size))
    (params : NandParameters := .empty) : Prop :=
  Circuit.HasNandCosts (fun _ ↦ u.circuit.algorithms.map Algorithm.name) u.nandWork rows params

namespace Fixed.Submission

variable {p : Problem}

def nandWork (u : Submission p) (name : String) (k : ℕ) :=
  match (List.finRange p.count).find? (fun i ↦ (p.sig k i).name == name) with
  | some i => (u.circuits k i).work
  | none => 0

abbrev HasNandCosts (u : Submission p) (rows : List (String × SigabaNeo.Size))
    (params : NandParameters := .empty) : Prop :=
  SigabaNeo.Circuit.HasNandCosts (fun k ↦ (List.finRange p.count).map fun i ↦ (p.sig k i).name)
    u.nandWork rows params

end Fixed.Submission

/-- Compare submissions under one frozen interpretation of their public sizes. -/
theorem Circuit.HasNandCosts.compareKey {params : NandParameters}
    {names names' : ℕ → List String} {work work' : String → ℕ → ℕ}
    {xs ys : List (String × Size)}
    (hx : HasNandCosts names work xs params) (hy : HasNandCosts names' work' ys params)
    {name : String} {a b : Size} (ha : (name, a) ∈ xs) (hb : (name, b) ∈ ys)
    {u v : Asymptotic.Key} (hu : Asymptotic.Key.normalize params.rates a = some u)
    (hv : Asymptotic.Key.normalize params.rates b = some v)
    {o : Ordering} (h : Asymptotic.Key.compare? u v = some o) :
    Asymptotic.Verdict (work name) (work' name) o :=
  Asymptotic.Key.compare_sound ((hx _ ha).mono fun _ hk ↦ hk.2)
    ((hy _ hb).mono fun _ hk ↦ hk.2) hu hv h

/-- Select the requested names before normalizing their exact cost formulas.
Missing or ambiguous names and unsupported formulas cannot yield a partial score. -/
def Circuit.asymptoticCosts (rows : List (String × Size)) (order : Option (List String))
    (rates : List (String × Rate) := []) : Option (List (String × Asymptotic.Key)) := do
  let names := rows.map Prod.fst
  let paramNames := rates.map Prod.fst
  guard (paramNames.Nodup && !paramNames.contains "")
  guard (names.Nodup && !names.contains "")
  let wanted := order.getD names
  guard (!wanted.isEmpty && wanted.Nodup)
  wanted.mapM fun name ↦ do
    let (_, e) ← rows.find? fun row ↦ row.1 == name
    return (name, ← Asymptotic.Key.normalize rates e)

/-- Evidence belongs to the submitted network and can be reused across comparisons. -/
abbrev Submission.NandCosts (u : Submission P R) (params : NandParameters := .empty) :=
  {rows : List (String × Size) // u.HasNandCosts rows params}

variable {params : NandParameters}

def Submission.score (u : Submission P R) (costs : u.NandCosts params) (order : List String) :
    Option (List Asymptotic.Key) :=
  (asymptoticCosts costs.val (some order) params.rates).map (List.map Prod.snd)

/-- Apply the current eligibility policy, then score only entries with proofs
for every requested algorithm. The index is never a scoring parameter. -/
def certifiedScores (entries : List (CheckedSubmission P R)) (order : List String)
    (eligible : CheckedSubmission P R → Bool)
    (evidence : ∀ e ∈ entries, Option (e.submission.NandCosts params)) :
    List (List Asymptotic.Key × CheckedSubmission P R) :=
  entries.attach.filterMap fun e ↦
    if eligible e.val then
      let key := (evidence e.val e.property).bind fun costs ↦ e.val.submission.score costs order
      key.map fun score ↦ (score, e.val)
    else none

/-- Use the sparse order to propose a stable sort, then validate every neighboring
pair. A conflict at the first differing order returns no ranking. -/
def Circuit.certifiedOrder {α : Type*} (scores : List (List Asymptotic.Key × α)) :
    Option (List α) :=
  let sorted := scores.mergeSort fun x y ↦ decide (x.1 ≤ y.1)
  if (sorted.zip sorted.tail).all fun (x, y) => Asymptotic.Key.before x.1 y.1 then
    some (sorted.map Prod.snd)
  else none

/-- Preserve submission order when the cost functions agree eventually. -/
def rankSubmissions (entries : List (CheckedSubmission P R)) (order : List String)
    (eligible : CheckedSubmission P R → Bool)
    (evidence : ∀ e ∈ entries, Option (e.submission.NandCosts params)) :
    Option (List (CheckedSubmission P R)) :=
  certifiedOrder (certifiedScores entries order eligible evidence)

def Standings.ranked [Fintype P.PropIndex] (s : Standings P R) (order : List String)
    (evidence : ∀ e ∈ s.entries, Option (e.submission.NandCosts params)) :
    Option (List (CheckedSubmission P R)) :=
  rankSubmissions s.entries order (fun e ↦ decide (e.submission.Valid s.strength)) evidence

/-- Compare registries for the same problem, preserving board order on ties. -/
def Standings.rankedTogether [Fintype P.PropIndex] (boards : List ((R : Registry) × Standings P R))
    (order : List String)
    (evidence : ∀ b ∈ boards, ∀ e ∈ b.2.entries, Option (e.submission.NandCosts params)) :
    Option (List ((R : Registry) × CheckedSubmission P R)) :=
  let scored := boards.attach.flatMap fun b ↦
    let s := b.val.2
    let rows := certifiedScores s.entries order (fun e ↦ decide (e.submission.Valid s.strength))
      (evidence b.val b.property)
    rows.map fun (key, e) ↦ (key, (⟨b.val.1, e⟩ : (R : Registry) × CheckedSubmission P R))
  certifiedOrder scored

end SigabaNeo
