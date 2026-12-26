import SigabaNeoStd.Machines.Prog.ExactLeaves
import SigabaNeoStd.Machines.Prog.CoinFree

/-!
# Exact running times of compiled tape programs

For a coin-free, well-formed program `p` and a store `s`, `exactTime p s` is the step at which the
compiled machine `compile p`, started on the words of `s`, **first** halts. It is defined by
recursion on the program and the actual store:

* a primitive costs exactly `2 (maxLen s + pad) + 3` (its column machine sweeps every tape);
* `seq p q` costs `exactTime p s + exactTime q (run p s)`;
* a branch costs one test step plus the cost of the branch taken;
* `loop i body` costs one test step plus, if tape `i` is blank, one halting step, and otherwise,
  for each of the `|s i|` rounds `j`, from the store `t_j` reached after `j` rounds,
  `2 maxLen t_j + 3` (dropping the first counter bit), the body from `tailAt i t_j`, and one blank
  test.

## Main results

* `exactWords_compile`: from the words of `s`, the compiled machine first halts at
  `exactTime p s`, holding the words `run p s` (output unchanged).
* `compile_eq_ofDeterministic`: the compiled machine of a coin-free program is the embedding of a
  deterministic machine, `detOf (compile p)`; `compile_haltsAt` states the exact halting step as
  `MultiTapeTM.HaltsAt` of that machine.
* `runWith_compile`: the fair-coin run of the compiled machine, with any clock `t` and any oracle
  interpretation, is the point mass at the deterministic run; `compile_halted_iff` then says that
  the run with clock `t` has halted (on every coin sequence) exactly when `exactTime p s ≤ t`.
-/

namespace SigabaNeo.Tape

open Cslib Turing MultiTapeMachine MultiTapePTM Exact

variable {k : ℕ}

namespace Prog

/-- One round of a loop on the store `t`: drop the first bit of the counter `i`, run `body`. -/
def roundStep (i : Fin k) (body : Prog k) (t : Store k) : Store k := run body (tailAt i t)

/-- **The exact step count** of the compiled machine of a coin-free program on the store `s`. -/
def exactTime : Prog k → Store k → ℕ
  | prim p, s => 2 * (maxLen s + p.pad) + 3
  | coin _, s => 2 * maxLen s + 4
  | seq p q, s => exactTime p s + exactTime q (run p s)
  | ifBlank i p q, s => 1 + if s i = [] then exactTime p s else exactTime q s
  | ifBit i p q, s => 1 + if hd (s i) = true then exactTime p s else exactTime q s
  | loop i body, s => 1 +
      if s i = [] then 1
      else ∑ j ∈ Finset.range (s i).length,
        ((2 * maxLen ((roundStep i body)^[j] s) + 3 +
          exactTime body (tailAt i ((roundStep i body)^[j] s))) + 1)

theorem exactTime_prim (p : Prim k) (s : Store k) :
    exactTime (prim p) s = 2 * (maxLen s + p.pad) + 3 := rfl

theorem exactTime_seq (p q : Prog k) (s : Store k) :
    exactTime (seq p q) s = exactTime p s + exactTime q (run p s) := rfl

theorem exactTime_ifBlank (i : Fin k) (p q : Prog k) (s : Store k) :
    exactTime (ifBlank i p q) s = 1 + if s i = [] then exactTime p s else exactTime q s := rfl

theorem exactTime_ifBit (i : Fin k) (p q : Prog k) (s : Store k) :
    exactTime (ifBit i p q) s = 1 + if hd (s i) = true then exactTime p s else exactTime q s := rfl

theorem exactTime_loop (i : Fin k) (body : Prog k) (s : Store k) :
    exactTime (loop i body) s = 1 +
      if s i = [] then 1
      else ∑ j ∈ Finset.range (s i).length,
        ((2 * maxLen ((roundStep i body)^[j] s) + 3 +
          exactTime body (tailAt i ((roundStep i body)^[j] s))) + 1) := rfl

theorem run_loop_roundStep (i : Fin k) (body : Prog k) (s : Store k) :
    run (loop i body) s = (roundStep i body)^[(s i).length] s := rfl

/-- The counter after `j` rounds of a well-formed loop. -/
theorem roundStep_iter_counter (i : Fin k) (body : Prog k) (hc : body.CoinFree)
    (hp : body.Preserves i) (s : Store k) :
    ∀ j, ((roundStep i body)^[j] s) i = (s i).drop j
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', roundStep, run_eq_of_preserves body hc hp, tailAt,
      Function.update_self, roundStep_iter_counter i body hc hp s j, List.tail_drop]

/-! ### Coin-freeness of the compiled machine -/

theorem coinFree_compile : ∀ (p : Prog k), p.CoinFree → Exact.CoinFree (compile p)
  | prim _, _ => coinFree_ofDeterministic _
  | coin _, h => absurd h (by simp [CoinFree, coinFreeB])
  | seq p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    exact coinFree_seq (coinFree_compile p h.1) (coinFree_compile q h.2)
  | ifBlank i p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    exact coinFree_branch i (coinFree_compile q h.2) (coinFree_compile p h.1)
  | ifBit i p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    exact coinFree_branchBit i (coinFree_compile p h.1) (coinFree_compile q h.2)
  | loop i body, h =>
    coinFree_branch i (coinFree_repeatUntilBlank i
      (coinFree_seq (coinFree_ofDeterministic _) (coinFree_compile body h)))
      (coinFree_ofDeterministic _)

/-- **The compiled machine of a coin-free program is deterministic**: it is the embedding of the
deterministic machine `detOf (compile p)`. -/
theorem compile_eq_ofDeterministic (p : Prog k) (hc : p.CoinFree) :
    compile p = ofDeterministic (detOf (compile p)) :=
  eq_ofDeterministic (coinFree_compile p hc)

/-! ### Exact time of the compiled machine -/

/-- **Exact time of the compiled machine.** For a coin-free, well-formed program, the compiled
machine started on the words of `s` is live before step `exactTime p s`, halted at that step, and
holds the words `run p s` with the output unchanged. -/
theorem exactWords_compile (p : Prog k) (hp : p.WF) (hc : p.CoinFree) (x : List Bool)
    (out : List Bool) : ∀ s : Store k, ExactWords (compile p) x s out (exactTime p s) (run p s) := by
  induction p with
  | prim p => intro s; exact p.exactWords x s out
  | coin i => exact absurd hc (by simp [CoinFree, coinFreeB])
  | seq p q ihp ihq =>
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    intro s
    exact (ihp hp.1 hc.1 s).seq (ihq hp.2 hc.2 (run p s))
  | ifBlank i p q ihp ihq =>
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    intro s
    rw [exactTime_ifBlank, run_ifBlank]
    by_cases hi : s i = []
    · simp only [hi, ↓reduceIte]
      exact ExactWords.branch_nil i (compile q) hi (ihp hp.1 hc.1 s)
    · simp only [hi, ↓reduceIte]
      exact ExactWords.branch_ne_nil i (compile p) hi (ihq hp.2 hc.2 s)
  | ifBit i p q ihp ihq =>
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    intro s
    rw [exactTime_ifBit, run_ifBit]
    by_cases hi : hd (s i) = true
    · simp only [hi, ↓reduceIte]
      exact ExactWords.branchBit_true i (compile q) ((head?_eq_some_true _).mpr hi)
        (ihp hp.1 hc.1 s)
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]
      exact ExactWords.branchBit_false i (compile p) (fun h => hi ((head?_eq_some_true _).mp h))
        (ihq hp.2 hc.2 s)
  | loop i body ih =>
    have hcb : body.CoinFree := hc
    intro s
    rw [exactTime_loop, run_loop_roundStep]
    by_cases h0 : s i = []
    · simp only [h0, ↓reduceIte, List.length_nil, Function.iterate_zero, id_eq]
      exact ExactWords.branch_nil i _ h0 (exactWords_haltTM x s out)
    · simp only [h0, ↓reduceIte]
      obtain ⟨n, hn⟩ : ∃ n, (s i).length = n + 1 :=
        Nat.exists_eq_succ_of_ne_zero (fun h => h0 (List.length_eq_zero_iff.mp h))
      rw [hn]
      refine ExactWords.branch_ne_nil i _ h0 ?_
      have hcnt := roundStep_iter_counter i body hcb hp.2 s
      refine ExactWords.repeatUntilBlank i out (roundStep i body)
        (fun t => 2 * maxLen t + 3 + exactTime body (tailAt i t)) n s (fun j _ => ?_)
        (fun j hj => ?_) ?_
      · rw [Function.iterate_succ_apply']
        exact (exactWords_tail i x _ out).seq (ih hp.1 hcb _)
      · rw [hcnt, ← List.length_pos_iff, List.length_drop]; omega
      · rw [hcnt, ← List.length_eq_zero_iff, List.length_drop]; omega

/-- **The exact halting step, deterministically.** The deterministic machine of the compiled
machine (`compile p = ofDeterministic (detOf (compile p))`) first halts at `exactTime p s`, with
the words `run p s`. -/
theorem compile_haltsAt (p : Prog k) (hp : p.WF) (hc : p.CoinFree) (x : List Bool) (s : Store k)
    (out : List Bool) :
    (detOf (compile p)).HaltsAt (wordsCfg x (some (compile p).initial) s out) (exactTime p s) ∧
      (detOf (compile p)).runFrom (wordsCfg x (some (compile p).initial) s out) (exactTime p s) =
        wordsCfg x none (run p s) out := by
  have h := exactWords_compile p hp hc x out s
  exact ⟨haltsAt_detOf h.1, by rw [runFrom_detOf]; exact h.2⟩

/-- **The fair-coin run of the compiled machine is a point mass**, for every clock `t`, every
starting configuration and every interpretation of the (absent) oracle channels: the coins are
drawn and ignored. -/
theorem runWith_compile (p : Prog k) (hc : p.CoinFree) {x : List Bool} {OracleState : Type}
    (oracle : Empty × List Bool → StateT OracleState PMF (List Bool)) (t : ℕ)
    (cfg : MultiTapeMachine.Config k Bool p.State Empty x) (st : OracleState) :
    ProbOracleComp.runWith oracle ((compile p).runOracleConfigFrom t cfg) st =
      PMF.pure ({ cfg with tapes := drun (compile p) cfg.tapes t }, st) := by
  have h := run_interpret_runOracleConfigFrom_ofDeterministic (detOf (compile p)) oracle t cfg st
  rw [← compile_eq_ofDeterministic p hc, runFrom_detOf] at h
  exact h

/-- **On every coin sequence**, the run of the compiled machine with clock `t` from the words of
`s` has halted exactly when `t ≥ exactTime p s`, and then holds the words `run p s`. -/
theorem compile_halted_iff (p : Prog k) (hp : p.WF) (hc : p.CoinFree) {x : List Bool}
    {OracleState : Type} (oracle : Empty × List Bool → StateT OracleState PMF (List Bool))
    (t : ℕ) (cfg : MultiTapeMachine.Config k Bool p.State Empty x) (s : Store k) (out : List Bool)
    (hcfg : cfg.tapes = wordsCfg x (some (compile p).initial) s out) (st : OracleState) :
    ∀ r ∈ (ProbOracleComp.runWith oracle ((compile p).runOracleConfigFrom t cfg) st).support,
      (r.1.tapes.state = none ↔ exactTime p s ≤ t) ∧
        (exactTime p s ≤ t → r.1.tapes = wordsCfg x none (run p s) out) := by
  intro r hr
  rw [runWith_compile p hc, PMF.support_pure, Set.mem_singleton_iff] at hr
  subst hr
  have h := exactWords_compile p hp hc x out s
  simp only [hcfg]
  refine ⟨⟨fun hh => h.1.le_of_halted hh, fun ht => ?_⟩, fun ht => ?_⟩
  · rw [h.1.drun_eq ht]; exact h.1.1
  · rw [h.1.drun_eq ht, h.2]

end Prog

end SigabaNeo.Tape
