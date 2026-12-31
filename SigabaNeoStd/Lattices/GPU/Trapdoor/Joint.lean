import SigabaNeoStd.Lattices.GPU.Trapdoor.Preimage

/-!
# Joint law of the public row and a signed preimage

The target may depend arbitrarily on the public row. A missing row
represents key-generation failure. A missing preimage in a present row
represents sampling failure. Neither event is conditioned away.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

open SigabaNeo.Lattices.Trapdoor.MP12.Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

abbrev Observation (w : ℕ) := Option (Public w × Option (Generated.Coordinates w))

variable {b w : ℕ} (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60)
  (target : Public w → Target)

def trace (r : KeyTape 1024 136 w 5 3) : PMF (Observation w) :=
  match e : keyGen b r with
  | none => PMF.pure none
  | some (a,t) =>
    (samplePreLaw (show Generated b a t from ⟨hb, hc, hw, r, e⟩) (target a)).map
      fun x ↦ some (a,x)

def joint := (PMF.uniformOfFintype _).bind (trace hb hc hw target)

/-- The public reference uses only the row and the supplied target.
It reports failure if the coset is empty. -/
def publicReply (b : ℕ) (a : Public w) (u : Target) : PMF (Option (Generated.Coordinates w)) :=
  match cosetGauss (flatFin (oneRow a)) (coeffOrder (fun _ : Unit ↦ u)) (S b)
      (by unfold S G; positivity) with
  | none => PMF.pure none
  | some d => d.map some

theorem reply_close {a : Public w} {t : Secret w} (h : Generated b a t) (u : Target) :
    CloseTo (samplePreLaw h u) (publicReply b a u) (ENNReal.ofReal (1/2^149)) := by
  obtain ⟨d, hd, hclose⟩ := samplePre_close h u
  rw [publicReply, hd]
  exact hclose

def publicView (b : ℕ) (target : Public w → Target) : Option (Public w) → PMF (Observation w)
  | none => PMF.pure none
  | some a => (publicReply b a (target a)).map fun x ↦ some (a,x)

def ideal (b : ℕ) (target : Public w → Target) : PMF (Observation w) :=
  ((PMF.uniformOfFintype (Public w)).map some).bind (publicView b target)

theorem trace_close (r : KeyTape 1024 136 w 5 3) :
    CloseTo (trace hb hc hw target r) (publicView b target ((keyGen b r).map Prod.fst))
      (ENNReal.ofReal (1/2^149)) := by
  unfold trace
  split
  · rename_i he
    rw [he]
    exact (CloseTo.refl _).mono zero_le
  · rename_i a t he
    let h : Generated b a t := ⟨hb, hc, hw, r, he⟩
    have e : publicView b target ((keyGen b r).map Prod.fst) =
        (publicReply b a (target a)).map (fun x ↦ some (a,x)) := by
      rw [he]
      rfl
    exact e.symm ▸ (reply_close h (target a)).map (fun x ↦ some (a,x))

/-- Simulating the whole observation costs the sum of public-row and
conditional preimage errors. No property of the target function is used. -/
theorem joint_close :
    CloseTo (joint hb hc hw target) (ideal b target) (ENNReal.ofReal (1/2^130)) := by
  have hk := (keyGen_uniform b hw).bind_left (publicView b target)
  rw [PMF.bind_map, PMF.bind_map] at hk
  simp only [Function.comp_def] at hk
  have hs := CloseTo.bind_right (PMF.uniformOfFintype (KeyTape 1024 136 w 5 3))
    (f := trace hb hc hw target)
    (g := fun r ↦ publicView b target ((keyGen b r).map Prod.fst))
    (fun r _ ↦ trace_close hb hc hw target r)
  have h' : CloseTo
      ((PMF.uniformOfFintype (KeyTape 1024 136 w 5 3)).bind
        fun r ↦ publicView b target ((keyGen b r).map Prod.fst))
      (ideal b target) ((2^131:ℝ≥0∞)⁻¹) := by
    unfold ideal
    exact hk
  refine (hs.trans h').mono ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_ofReal, ENNReal.toReal_pow, ENNReal.toReal_inv]

end
end SigabaNeo.Lattices.GPU.Trapdoor
