import SigabaNeoStd.Lattices.GPU.Trapdoor.Scripts

/-!
# Fixed proposal arrays and a shared tie reserve

A white warp has one prefix per candidate lane and a second array of
24 comparison triples. Consecutive tied lanes take consecutive triples.
The proof also processes the suffix of the last ballot, which may cause
exhaustion even when 128 earlier coefficients have already been found.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

open SigabaNeo.Lattices.Trapdoor.MP12.Stream

namespace Warp

abbrev Tape (m n t : ℕ) := (Fin n → Words64 m) × (Fin t → Words64 3)

variable {α : Type} {m n t k : ℕ} {ε : ℝ≥0∞} {p : Plan α k} {trial : PMF (Option ℤ)}

def head (m n t : ℕ) : Tape m (n+1) t ≃ Words64 m × Tape m n t :=
  (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (n+1) ↦ Words64 m)).symm
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

def reserve (m n t : ℕ) : Tape m n (t+1) ≃ Words64 3 × Tape m n t :=
  (Equiv.prodComm _ _).trans <|
    (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (t+1) ↦ Words64 3)).symm
      (Equiv.refl _)).trans <| (Equiv.prodAssoc _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))

/-- Issue one request and advance the tie cursor only on the slow path. -/
def issue (r : Request) (next : ∀ i, Option ℤ → Tape m n i → Option α) :
    (t : ℕ) → Tape m n t → Option α
  | 0, v => match r with
    | .now z => next 0 z v
    | .tie _ => none
  | t+1, v => match r with
    | .now z => next (t+1) z v
    | .tie g => let u := reserve m n t v; next t (g u.1) u.2

theorem issue_law (r : Request) (next : ∀ i, Option ℤ → Tape m n i → Option α)
    (d : ℕ → Option ℤ → PMF (Option α)) (h0 : ∀ z, d 0 z = PMF.pure none)
    (hd : ∀ i z, (PMF.uniformOfFintype (Tape m n i)).map (next i z) = d (i+1) z) :
    (PMF.uniformOfFintype (Tape m n t)).map (issue r next t) =
      r.law.bind fun z ↦ d (if z.2 then t else t+1) z.1 := by
  cases r with
  | now z =>
    rw [show (Request.now z).law = PMF.pure (z,false) from PMF.map_const _ _, PMF.pure_bind]
    cases t <;> exact hd _ _
  | tie g =>
    rw [Request.law, PMF.bind_map]
    simp only [Function.comp_def, Request.result, ↓reduceIte]
    cases t with
    | zero =>
      simp only [h0, PMF.bind_const]
      exact PMF.map_const _ _
    | succ t =>
      refine (map_split (reserve m n t) (fun a ↦ next t (g a))).trans ?_
      exact congrArg (PMF.bind _) (funext fun a ↦ hd t (g a))

def lane (s : Slot ε m trial) (next : ∀ i, Option ℤ → Tape m n i → Option α)
    (t : ℕ) (v : Tape m (n+1) t) : Option α :=
  let u := head m n t v
  issue (s.read (cut s.words s.bound u.1).1) next t u.2

theorem lane_law (s : Slot ε m trial) (next : ∀ i, Option ℤ → Tape m n i → Option α)
    (d : ℕ → Option ℤ → PMF (Option α)) (h0 : ∀ z, d 0 z = PMF.pure none)
    (hd : ∀ i z, (PMF.uniformOfFintype (Tape m n i)).map (next i z) = d (i+1) z) :
    (PMF.uniformOfFintype (Tape m (n+1) t)).map (lane s next t) =
      s.μ.bind fun z ↦ d (if z.2 then t else t+1) z.1 := by
  refine (map_split (head m n t) (fun a ↦
    issue (s.read (cut s.words s.bound a).1) next t)).trans ?_
  have hu : (PMF.uniformOfFintype (Words64 m)).map (Prod.fst ∘ cut s.words s.bound) =
      PMF.uniformOfFintype (Words64 s.words) :=
    Words.Balanced.fst.comp (Words.Balanced.equiv (cut s.words s.bound))
  rw [Slot.μ, trialLaw, ← hu, PMF.bind_map, PMF.bind_bind]
  exact congrArg (PMF.bind _) (funext fun _ ↦ issue_law _ _ d h0 hd)

variable (pad : Slot ε m trial)

def read : (n : ℕ) → {k : ℕ} → {p : Plan α k} → Script ε m p →
    (t : ℕ) → Tape m n t → Option α
  | 0, _, _, .done x, _ => fun _ ↦ some x
  | 0, _, _, .step _ _, _ => fun _ ↦ none
  | n+1, _, _, .done x, t =>
    if (n+1) % 32 = 0 then fun _ ↦ some x
    else lane pad (fun i _ ↦ read n (.done x) i) t
  | n+1, _, _, .step s rest, t =>
    lane s (fun i z ↦ match z with
      | none => read n (.step s rest) i
      | some j => read n (rest j) i) t

theorem read_law (n : ℕ) {k : ℕ} {p : Plan α k} (sc : Script ε m p) (t : ℕ) :
    (PMF.uniformOfFintype (Tape m n t)).map (read pad n sc t) =
      warp (pad.μ.map Prod.snd) n (t+1) sc := by
  induction n generalizing k p sc t with
  | zero => cases sc <;> exact PMF.map_const _ _
  | succ n ih =>
    cases sc with
    | done x =>
      rw [read, warp]
      split
      · exact PMF.map_const _ _
      · rw [PMF.bind_map]
        exact lane_law pad _ (fun i _ ↦ warp (pad.μ.map Prod.snd) n i (.done x))
          (fun _ ↦ by rw [warp]) (fun i _ ↦ ih _ i)
    | step s rest =>
      rw [read, warp]
      let d := fun i (z : Option ℤ) ↦ match z with
        | none => warp (pad.μ.map Prod.snd) n i (.step s rest)
        | some j => warp (pad.μ.map Prod.snd) n i (rest j)
      exact lane_law s _ d (fun z ↦ by cases z <;> simp only [d, warp])
        (fun i z ↦ by cases z <;> exact ih _ i)

end Warp

namespace Geometric

abbrev WhiteTape (b : ℕ) := Warp.Tape (stepWords (whiteHalf b)) 768 24

variable {b : ℕ} (hb : 2 ≤ b)

def readWhite : WhiteTape b → Option (ZV 128) :=
  Warp.read (whiteSlot hb) 768
    (batchScript (Source.white b) (white_scale hb) (Double.PTX.white_supported hb)
      le_rfl 128 Plan.done Script.done) 24

theorem readWhite_law :
    (PMF.uniformOfFintype (WhiteTape b)).map (readWhite hb) = whiteStream hb :=
  Warp.read_law _ _ _ _

end Geometric

end
end SigabaNeo.Lattices.GPU.Trapdoor
