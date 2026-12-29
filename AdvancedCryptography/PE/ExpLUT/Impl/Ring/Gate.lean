import SigabaNeoStd.Machines.ComponentMachine.Branch

/-!
# Gated machines for the ExpLUT ring Components

A machine that tests, by `MultiTapeTM.branch`, whether the elements of a Component call are zero in
number (a blank tape), and then either runs a tape program on all tapes followed by `relay` (the
outputs moved past the parameter tapes), or a small oblivious program on a few selected tapes
(`extendTapes`), which never touches the parameter tapes. The first case pays for the parameter
words, the second does not, so a call on zero elements takes a constant number of steps.

* `detRun_relay`: the exact run of `relay component p` on an admissible input, in the time on the zero
  inputs, when the time of `p` depends only on public words (`ObP`).
* `detRun_obl`: the exact run of an oblivious program on selected tapes.
* `relay_bounds`: the time of `relay component p` within a constant factor of that of `p`.
* `tight_split`: a two-sided bound from one for the calls on elements and a constant bound for
  the others.
-/

namespace SigabaNeo.ComponentMachines.ExpLUTRing

open Cslib Turing SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

variable {k m : ℕ}

/-- The deterministic machine of a program. -/
noncomputable abbrev detP (p : Prog k) := Exact.detOf (compile p)

/-- **The run of `relay component p`** on an admissible input takes the time it takes on the zero
inputs. -/
theorem detRun_relay (component : Circuit.Component) (p : Prog k) (hp : p.WF) (hc : p.CoinFree)
    {P : Finset (Fin k)} (hP : ∀ i ∈ P, ParamOrBlank component i.val) (ho : ObP P p) {ps : List ℕ}
    {xs : List (List ℕ)} (hx : component.Admissible ps xs) :
    DetRun (detP (relay component p)) (component.inputStore k ps xs) (exactTime (relay component p) (canon component k ps))
      (run (relay component p) (component.inputStore k ps xs)) := by
  have hA := ho.agree (agree_canon component hP hx)
  rw [← exactTime_relay_congr component p hA.1 hA.2.1]
  exact detRun_prog _ (wf_relay component hp) (coinFree_relay component hc) _

/-- The run of `relay component p` from the time and the final word lengths of `p`. -/
theorem detRun_relay' (component : Circuit.Component) (p : Prog k) (hp : p.WF) (hc : p.CoinFree) {s s' : Store k}
    (ht : exactTime p s = exactTime p s') (hl : SameLens (run p s) (run p s')) :
    DetRun (detP (relay component p)) s (exactTime (relay component p) s') (run (relay component p) s) := by
  rw [← exactTime_relay_congr component p ht hl]
  exact detRun_prog _ (wf_relay component hp) (coinFree_relay component hc) _

/-- Two parts with public tapes `P` in the first and `P' ⊆ P` in the second. -/
theorem ObP.agree_seq {P P' : Finset (Fin k)} {p q : Prog k} (hp : ObP P p) (hq : ObP P' q)
    (hPP : P' ⊆ P) {s s' : Store k} (hs : Agree P s s') :
    exactTime (.seq p q) s = exactTime (.seq p q) s' ∧
      SameLens (run (.seq p q) s) (run (.seq p q) s') := by
  obtain ⟨e₁, a₁⟩ := hp.agree hs
  have a₂ : Agree P' (run p s) (run p s') := ⟨a₁.1, fun i hi => a₁.2 i (hPP hi)⟩
  obtain ⟨e₂, a₃⟩ := hq.agree a₂
  exact ⟨by simp only [exactTime, e₁, e₂], a₃.1⟩

/-- **An oblivious program on the tapes `e`** takes the time it takes on any store of the same
word lengths. -/
theorem detRun_obl (e : Fin m ↪ Fin k) (q : Prog m) (hq : q.WF) (hc : q.CoinFree) (ho : q.Obl)
    {s s' : Store k} (hs : SameLens s s') :
    DetRun ((detP q).extendTapes e) s (exactTime q (fun j => s' (e j)))
      (place e s (run q (fun j => s (e j)))) := by
  rw [← ho.exactTime_eq (fun j => hs (e j))]
  exact detRun_progE e q hq hc s

/-- The time of `relay component p` is that of `p` up to a constant factor. -/
theorem relay_bounds (component : Circuit.Component) {p : Prog k} (hch : p.charges = true) (s : Store k) :
    exactTime p s ≤ exactTime (relay component p) s ∧
      exactTime (relay component p) s ≤ (5 * component.outputs.length + 1) * exactTime p s :=
  ⟨le_exactTime_relay component p s, exactTime_relay_le_mul component hch s⟩

/-- **Two-sided bounds by cases**: a constant bound where the cost is `0`, and two-sided bounds
elsewhere. -/
theorem tight_split (component : Circuit.Component) (cost : Circuit.Size) (T : List ℕ → ℕ) (Z : List ℕ → Prop)
    (C0 : ℕ) (hz : ∀ ps, ps.length = component.params.length → Z ps →
      T ps ≤ C0 ∧ cost.eval 0 (component.env ps) = 0)
    (hnz : ∃ C, 0 < C ∧ ∀ ps, ps.length = component.params.length → ¬ Z ps →
      T ps ≤ C * (cost.eval 0 (component.env ps) + 1) ∧ cost.eval 0 (component.env ps) ≤ C * T ps) :
    ∃ C, 0 < C ∧ ∀ ps, ps.length = component.params.length →
      T ps ≤ C * (cost.eval 0 (component.env ps) + 1) ∧ cost.eval 0 (component.env ps) ≤ C * T ps := by
  obtain ⟨C, hC, h⟩ := hnz
  refine ⟨C + C0, by omega, fun ps hps => ?_⟩
  by_cases hZ : Z ps
  · obtain ⟨h1, h2⟩ := hz ps hps hZ
    rw [h2]; constructor <;> nlinarith
  · obtain ⟨h1, h2⟩ := h ps hps hZ
    constructor <;> nlinarith

end SigabaNeo.ComponentMachines.ExpLUTRing
