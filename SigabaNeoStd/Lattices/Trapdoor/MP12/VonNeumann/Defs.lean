import Cslib.Probability.PMF

/-!
# Von Neumann's alternating comparison chain

A finite list of coin triples decides acceptance. The chain continues while both
proposal coordinates fall below `m` and the third coordinate falls below the current
threshold, which it then replaces. Every continued link flips the verdict.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.VonNeumann

/-- One link continues when both proposals are below `m` and the draw is below `a`. -/
def step (m : ℕ) (a : ℕ) (u v r : ℕ) : Bool := decide (u < m ∧ v < m ∧ r < a)

/-- The verdict of the chain with threshold `a` on the remaining triples. -/
def run (m : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | a, (u, v, r) :: rest => if step m a u v r then !(run m r rest) else true

@[simp] theorem run_nil (m a : ℕ) : run m a [] = true := rfl

@[simp] theorem run_cons (m a u v r : ℕ) (rest : List (ℕ × ℕ × ℕ)) :
    run m a ((u, v, r) :: rest) = if step m a u v r then !(run m r rest) else true := rfl

/-- `j` independent triples whose coordinates are uniform naturals below `L`. -/
noncomputable def triples (L : ℕ) [NeZero L] : ℕ → PMF (List (ℕ × ℕ × ℕ))
  | 0 => PMF.pure []
  | j + 1 =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin L)).bind fun u =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin L)).bind fun v =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin L)).bind fun r =>
    (triples L j).bind fun rest => PMF.pure ((u.val, v.val, r.val) :: rest)

@[simp] theorem triples_zero (L : ℕ) [NeZero L] : triples L 0 = PMF.pure [] := rfl

/-- The head triple is drawn before the tail, as explicit binds. -/
theorem triples_succ_bind (L j : ℕ) [NeZero L] :
    triples L (j + 1) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin L)).bind fun u =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin L)).bind fun v =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin L)).bind fun r =>
      (triples L j).bind fun rest => PMF.pure ((u.val, v.val, r.val) :: rest) := rfl

/-- The head triple is drawn before the tail, in monadic form. -/
theorem triples_succ (L j : ℕ) [NeZero L] :
    triples L (j + 1) = (do
      let u ← Cslib.Probability.PMF.uniformOfFintype (Fin L)
      let v ← Cslib.Probability.PMF.uniformOfFintype (Fin L)
      let r ← Cslib.Probability.PMF.uniformOfFintype (Fin L)
      let rest ← triples L j
      pure ((u.val, v.val, r.val) :: rest)) := rfl

end SigabaNeo.Lattices.Trapdoor.MP12.VonNeumann
