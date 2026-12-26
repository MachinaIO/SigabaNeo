import SigabaNeoStd.Machines.Prog.Exact

/-!
# Evaluating exact step counts efficiently

A store is a function, so `Prog.run` and `Prog.exactTime` build chains of `Function.update`
closures that share nothing: reading one tape re-runs the whole history, so evaluating the step
count of a program takes time exponential in its nesting depth.

This module gives equivalent definitions that carry the words of the store in an array
(`Prog.runA`, `Prog.exactTimeA`), so every intermediate store is computed once, and walk the
iterates of a loop once (`Prog.loopSum`). They are registered with `@[csimp]`, so compiled code
(for instance the `steps` field of an implementation) uses them. The logical definitions and every
theorem about them are unchanged.
-/

namespace SigabaNeo.Tape

variable {k : ℕ}

namespace Prog

/-- The store whose words are the entries of an array (blank past its end). -/
def getS (v : Array (List Bool)) : Store k := fun i => v.getD i.val []

/-- The words of a store, in an array. -/
def toA (s : Store k) : Array (List Bool) := Array.ofFn s

@[simp] theorem getS_toA (s : Store k) : getS (toA s) = s := by
  funext i
  simp [getS, toA]

/-- `∑_{j < n} f (g^[j] t)`, walking the iterates of `g` once. -/
def loopSum {α : Type} (f : α → ℕ) (g : α → α) : ℕ → α → ℕ
  | 0, _ => 0
  | n + 1, t => f t + loopSum f g n (g t)

theorem loopSum_eq {α : Type} (f : α → ℕ) (g : α → α) :
    ∀ n t, loopSum f g n t = ∑ j ∈ Finset.range n, f (g^[j] t)
  | 0, _ => rfl
  | n + 1, t => by
    rw [loopSum, loopSum_eq f g n (g t), Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    exact Nat.add_comm _ _

/-- `run` on the array of the words of the store. -/
def runA : Prog k → Array (List Bool) → Array (List Bool)
  | prim p, v => toA (p.apply (getS v))
  | coin i, v => toA (Function.update (getS v) i [false])
  | seq p q, v => runA q (runA p v)
  | ifBlank i p q, v => if (getS v : Store k) i = [] then runA p v else runA q v
  | ifBit i p q, v => if hd ((getS v : Store k) i) = true then runA p v else runA q v
  | loop i body, v =>
    (fun u => runA body (toA (tailAt i (getS u))))^[((getS v : Store k) i).length] v

theorem iterate_getS {g : Array (List Bool) → Array (List Bool)} {f : Store k → Store k}
    (h : ∀ u, getS (g u) = f (getS u)) : ∀ n v, getS (g^[n] v) = f^[n] (getS v)
  | 0, _ => rfl
  | n + 1, v => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, iterate_getS h n, h]

theorem getS_runA : ∀ (p : Prog k) (v : Array (List Bool)), getS (runA p v) = run p (getS v)
  | prim p, v => by simp [runA, run]
  | coin i, v => by simp [runA, run]
  | seq p q, v => by simp [runA, getS_runA p, getS_runA q]
  | ifBlank i p q, v => by
    simp only [runA, run]
    split_ifs <;> simp [getS_runA p, getS_runA q]
  | ifBit i p q, v => by
    simp only [runA, run]
    split_ifs <;> simp [getS_runA p, getS_runA q]
  | loop i body, v => by
    simp only [runA, run]
    exact iterate_getS (fun u => by rw [getS_runA body, getS_toA]) _ v

/-- `run`, through arrays. -/
def runF (p : Prog k) (s : Store k) : Store k := getS (runA p (toA s))

@[csimp] theorem run_eq_runF : @run = @runF := by
  funext k p s
  simp [runF, getS_runA]

/-- `exactTime` on the array of the words of the store. -/
def exactTimeA : Prog k → Array (List Bool) → ℕ
  | prim p, v => 2 * (maxLen (getS v : Store k) + p.pad) + 3
  | coin _, v => 2 * maxLen (getS v : Store k) + 4
  | seq p q, v => exactTimeA p v + exactTimeA q (runA p v)
  | ifBlank i p q, v =>
    1 + if (getS v : Store k) i = [] then exactTimeA p v else exactTimeA q v
  | ifBit i p q, v =>
    1 + if hd ((getS v : Store k) i) = true then exactTimeA p v else exactTimeA q v
  | loop i body, v => 1 +
      if (getS v : Store k) i = [] then 1
      else loopSum
        (fun u => (2 * maxLen (getS u : Store k) + 3 +
          exactTimeA body (toA (tailAt i (getS u)))) + 1)
        (fun u => runA body (toA (tailAt i (getS u)))) ((getS v : Store k) i).length v

theorem exactTimeA_eq : ∀ (p : Prog k) (v : Array (List Bool)),
    exactTimeA p v = exactTime p (getS v)
  | prim p, v => rfl
  | coin _, v => rfl
  | seq p q, v => by simp [exactTimeA, exactTime, exactTimeA_eq p, exactTimeA_eq q, getS_runA]
  | ifBlank i p q, v => by simp [exactTimeA, exactTime, exactTimeA_eq p, exactTimeA_eq q]
  | ifBit i p q, v => by simp [exactTimeA, exactTime, exactTimeA_eq p, exactTimeA_eq q]
  | loop i body, v => by
    have hit : ∀ n, getS ((fun u => runA body (toA (tailAt i (getS u))))^[n] v) =
        (roundStep i body)^[n] (getS v) :=
      fun n => iterate_getS (fun u => by rw [getS_runA body, getS_toA]; rfl) n v
    rw [exactTimeA, exactTime, loopSum_eq]
    simp only [exactTimeA_eq body, getS_toA, hit]

/-- `exactTime`, through arrays. -/
def exactTimeF (p : Prog k) (s : Store k) : ℕ := exactTimeA p (toA s)

@[csimp] theorem exactTime_eq_exactTimeF : @exactTime = @exactTimeF := by
  funext k p s
  simp [exactTimeF, exactTimeA_eq]

end Prog

end SigabaNeo.Tape
