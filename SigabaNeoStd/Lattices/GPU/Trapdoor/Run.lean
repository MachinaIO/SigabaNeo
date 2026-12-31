import SigabaNeoStd.Lattices.GPU.Trapdoor.Lanes
import SigabaNeoStd.Lattices.GPU.Trapdoor.Warp
import SigabaNeoStd.Lattices.GPU.Trapdoor.Joint
import SigabaNeoStd.Lattices.GPU.Trapdoor.Accumulation
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Images
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Public

/-!
# A deterministic sampler on fixed tapes

Every tape consists of 64-bit words. The heading indices group the
disjoint arrays of the CUDA implementation. A tape for a later proposal
is ignored if an earlier proposal succeeds or runs out of words.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

open SigabaNeo.Lattices.Trapdoor.MP12.Profile
open SigabaNeo.Lattices.Trapdoor.MP12.Stream Geometric Matrix
open scoped Matrix

-- The product of all reserves needs the ordinary product and function
-- instances all the way down to 64-bit words.
set_option synthInstance.maxSize 2048
namespace Run

variable {α β : Type} {b w m n k : ℕ}

def array (e : Fin n × Fin m ≃ Fin k) (f : Fin n → α → Option (ZV m))
    (v : Fin n → α) : Option (ZV k) :=
  (collect fun i ↦ f i (v i)).map (blocks e)

theorem array_law [Fintype α] [Nonempty α] (e : Fin n × Fin m ≃ Fin k)
    (f : Fin n → α → Option (ZV m)) :
    (PMF.uniformOfFintype (Fin n → α)).map (array e f) =
      arrayLaw e (fun i ↦ (PMF.uniformOfFintype α).map (f i)) := by
  rw [arrayLaw, together, ← vector_map (fun _ ↦ PMF.uniformOfFintype α) f,
    vector_pi, PMF.pi_uniformOfFintype, PMF.map_comp, PMF.map_comp]
  rfl

def first (f : α → Option β) : (n : ℕ) → (Fin n → α) → Option β
  | 0, _ => none
  | n+1, v => match f (v 0) with
    | some x => some x
    | none => first f n (Fin.tail v)

theorem first_law [Fintype α] [Nonempty α] (f : α → Option β) (n : ℕ) :
    (PMF.uniformOfFintype (Fin n → α)).map (first f n) =
      Retry.first ((PMF.uniformOfFintype α).map f) n := by
  induction n with
  | zero => exact PMF.map_const _ _
  | succ n ih =>
    let g := fun a (v : Fin n → α) ↦ match f a with
      | some x => some x
      | none => first f n v
    refine (map_split (Fin.consEquiv (fun _ : Fin (n+1) ↦ α)).symm g).trans ?_
    rw [Retry.first, PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext a
    simp only [g, Function.comp_def]
    cases f a with
    | none => exact ih
    | some x => exact PMF.map_const _ _

abbrev White (b w : ℕ) := Fin ((136+w)*8) → WhiteTape b
abbrev Proposal (b w : ℕ) := White b w × Words64 3
abbrev Offline (b w : ℕ) := Fin 128 → Proposal b w
abbrev Online (b w : ℕ) := Fin (flatRows Unit 1024) → Words64 (columnWords b w)
abbrev Tape (b w : ℕ) := Offline b w × Online b w

variable {a : Public w} {t : Secret w} (h : Generated b a t) (u : Target)

def white : White b w → Option (Generated.Coordinates w) :=
  array (whiteOrder w) (fun _ ↦ readWhite h.base)

theorem white_law : (PMF.uniformOfFintype (White b w)).map (white h) = whiteLaw w h.base := by
  rw [white, array_law, whiteLaw]
  simp only [readWhite_law]

/-- Run the correction test with the two transform tables and the
absolute row sums of the signed primary inverse transform. -/
def check (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) :=
  Accumulator.compareBuffer b (Finset.univ.sup (Transform.normWord t))
    (Accumulator.bufferWith b (Transform.firstImage t p b) (Transform.secondImage t p b)
      (Transform.plane t))

include h in
theorem check_eq (p : Generated.Coordinates w) :
    check b t p = Accumulator.accept b (flatFin (rowX t)) p := by
  have ht := (generated_row (η := 2) (b := b) h.generated.choose_spec).2
  rw [check, (Transform.normWord_spec ht).1, Transform.firstImage_eq,
    Transform.secondImage_eq, Transform.plane_eq h]
  rfl

/-- Only rejection asks for a new tape. A shortage returns a final failure. -/
def proposalWith (test : Generated.Coordinates w → ComparisonCoin → Bool)
    (r : Proposal b w) : Option (Option (Generated.Coordinates w)) :=
  match white h r.1 with
  | none => some none
  | some p =>
    if test p (coin3 (triple r.2))
    then some (some p) else none

def proposal := proposalWith h (check b t)

theorem proposal_eq :
    proposal h = proposalWith h (Decision.accept (flatFin (rowX t)) (Decision.shift b)) := by
  funext r
  unfold proposal proposalWith
  cases ew : white h r.1 with
  | none => rfl
  | some p =>
    have hp : some p ∈ (whiteLaw w h.base).support := by
      rw [← white_law h, PMF.mem_support_map_iff]
      exact ⟨r.1, PMF.mem_support_uniformOfFintype _, ew⟩
    simp only [check_eq h, Accumulator.accept_eq h (whiteLaw_bound hp)]

theorem proposal_law :
    (PMF.uniformOfFintype (Proposal b w)).map (proposal h) = proposalLaw h := by
  let test := fun v (r : Words64 3) ↦ proposal h (v,r)
  refine (map_pair test).trans ?_
  rw [proposalLaw, ← white_law h, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext v
  simp only [Function.comp_def, test, proposal_eq h, proposalWith]
  cases white h v with
  | none => exact PMF.map_const _ _
  | some p =>
    rw [submit, Decision.acceptLaw, ← PMF.uniformOfFintype_map_equiv triple, PMF.map_comp,
      PMF.map_comp]
    rfl

def perturb (r : Offline b w) := (first (proposal h) 128 r).join

theorem perturb_eq (r : Offline b w) :
    perturb h r = (first (proposalWith h
      (Decision.accept (flatFin (rowX t)) (Decision.shift b))) 128 r).join := by
  rw [perturb, proposal_eq]

theorem perturb_law :
    (PMF.uniformOfFintype (Offline b w)).map (perturb h) = offline h := by
  rw [offline, ← proposal_law, ← first_law, PMF.map_comp]
  rfl

def digits (v : Fin (flatRows Unit 1024) → ZMod 2013265921) :
    Online b w → Option (ZV (flatRows (Fin w) 1024)) :=
  array (digitOrder 1024 (Equiv.punitProd (Fin w)))
    (fun i ↦ Lanes.read (gadgetScript (widths h.base h.cover) (v i)) (columnWords b w))

def sequentialDigits (v : Fin (flatRows Unit 1024) → ZMod 2013265921) :
    Online b w → Option (ZV (flatRows (Fin w) 1024)) :=
  array (digitOrder 1024 (Equiv.punitProd (Fin w)))
    (fun i ↦ (gadgetScript (widths h.base h.cover) (v i)).read (columnWords b w))

theorem digits_eq (v : Fin (flatRows Unit 1024) → ZMod 2013265921) :
    digits h v = sequentialDigits h v := by
  simp only [digits, sequentialDigits, Lanes.read_eq]

theorem digits_law (v : Fin (flatRows Unit 1024) → ZMod 2013265921) :
    (PMF.uniformOfFintype (Online b w)).map (digits h v) = digitLaw (widths h.base h.cover) v := by
  rw [digits_eq, sequentialDigits, array_law, digitLaw]
  simp only [Script.read_law, columnLaw]

/-- The online launch receives only the accepted proposal, the target and its
own tape. It cannot inspect a rejected proposal or its comparison coin. -/
def onlineDigits (p : Generated.Coordinates w) (r : Online b w) :=
  let v := coeffOrder (fun _ : Unit ↦ u) - coeffOrder (fun _ : Unit ↦ Transform.ap b a p)
  digits h v r

def finish (p : Generated.Coordinates w) (r : Online b w) : Option (Generated.Coordinates w) :=
  (onlineDigits h u p r).map fun z ↦ p + Recovery.outputCorrection b t z

def samplePre (r : Tape b w) : Option (Generated.Coordinates w) :=
  match perturb h r.1 with
  | none => none
  | some p => finish h u p r.2

/-- Coefficient-domain specification on the very same tape. It computes
the acceptance intervals from the matrix, visits candidates one at a time
and applies the gadget correction by integer matrix multiplication. -/
def reference (r : Tape b w) : Option (Generated.Coordinates w) :=
  let X := flatFin (rowX t)
  let offer := proposalWith h (Decision.accept X (Decision.shift b))
  match (first offer 128 r.1).join with
  | none => none
  | some p =>
    let v := coeffOrder (fun _ : Unit ↦ u) - syn (flatFin (oneRow a)) p
    (sequentialDigits h v r.2).map fun z ↦ p + X *ᵥ z

/-- Pointwise agreement includes rejection, exhaustion and unused suffixes. -/
theorem samplePre_eq : samplePre h u = reference h u := by
  funext r
  simp only [samplePre, finish, onlineDigits, reference, ← perturb_eq h, ← digits_eq h]
  cases ep : perturb h r.1 with
  | none => rfl
  | some p =>
    have hp : some p ∈ (offline h).support := by
      rw [← perturb_law h, PMF.mem_support_map_iff]
      exact ⟨r.1, PMF.mem_support_uniformOfFintype _, ep⟩
    simp only [Transform.ap_syn (Lifting.proposal_bound (offline_support h hp)) h.digits a]
    let y := coeffOrder (fun _ : Unit ↦ u) - syn (flatFin (oneRow a)) p
    change (digits h y r.2).map (fun z ↦ p + Recovery.outputCorrection b t z) =
      (digits h y r.2).map (fun z ↦ p + flatFin (rowX t) *ᵥ z)
    cases ez : digits h y r.2 with
    | none => rfl
    | some z =>
      have hz : some z ∈ (digitLaw (widths h.base h.cover) y).support := by
        rw [← digits_law h, PMF.mem_support_map_iff]
        exact ⟨r.2, PMF.mem_support_uniformOfFintype _, ez⟩
      simp only [Option.map_some, Recovery.outputCorrection_eq h (digitLaw_support _ hz).2]

/-- Exact law, with all exhaustion branches and each consumed suffix. -/
theorem samplePre_law :
    (PMF.uniformOfFintype (Tape b w)).map (samplePre h u) = samplePreLaw h u := by
  rw [samplePre_eq, ← PMF.uniformOfFintype_prod (Offline b w) (Online b w), PMF.map_bind,
    samplePreLaw, ← perturb_law h, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext v
  rw [PMF.map_comp]
  simp only [Function.comp_def, reference, ← perturb_eq h, ← digits_eq h]
  cases perturb h v with
  | none => exact PMF.map_const _ _
  | some p =>
    rw [online, ← digits_law h, PMF.map_comp]
    rfl

theorem samplePre_ok {r : Tape b w} {x : Generated.Coordinates w} (hx : samplePre h u r = some x) :
    (∑ i, a i * readMod (ι := Fin 136 ⊕ Fin w) (N := 1024) 2013265921 x i = u) ∧
      ∀ i, |x i| < 2^63 := by
  have hs : some x ∈ (samplePreLaw h u).support := by
    rw [← samplePre_law, PMF.mem_support_map_iff]
    exact ⟨r, PMF.mem_support_uniformOfFintype _, hx⟩
  exact ⟨samplePre_correct h u hs, samplePre_fits h u hs⟩

variable (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60) (target : Public w → Target)

def forKey (k : KeyTape 1024 136 w 5 3) : Tape b w → Observation w :=
  match e : keyGen b k with
  | none => fun _ ↦ none
  | some (a,t) =>
    let h : Generated b a t := ⟨hb, hc, hw, k, e⟩
    fun r ↦ some (a, samplePre h (target a) r)

theorem forKey_law (k : KeyTape 1024 136 w 5 3) :
    (PMF.uniformOfFintype (Tape b w)).map (forKey hb hc hw target k) =
      trace hb hc hw target k := by
  unfold forKey trace
  split <;> split
  · exact PMF.map_const _ _
  · grind
  · grind
  · rename_i a t he a' t' he'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans he'))
    rw [← samplePre_law, PMF.map_comp]
    rfl

def observe := Function.uncurry (forKey hb hc hw target)

theorem observe_law :
    (PMF.uniformOfFintype (KeyTape 1024 136 w 5 3 × Tape b w)).map (observe hb hc hw target) =
      joint hb hc hw target :=
  (map_pair (forKey hb hc hw target)).trans
    (congrArg (PMF.bind _) (funext (forKey_law hb hc hw target)))

end Run

end
end SigabaNeo.Lattices.GPU.Trapdoor
