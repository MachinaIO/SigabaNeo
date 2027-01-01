import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetParameters
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRequest

/-!
# One ballot on a strided coefficient tape

The guard and the prefix read agree with the cursor even on partial
ballots. An inactive lane offers the register value of the zero word.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Trial
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric
open scoped ENNReal
open RadixTrace (words cursor)
open Lanes (probe)

variable {m : ℕ} {ε : ℝ≥0∞} {μ : PMF (Option ℤ)} {p : Params}
    {s : Stream.Slot ε m μ}

def Params.step (p : Params) := stepWords (2^p.k)

theorem Params.steps (p : Params) : p.step = 1 ∨ p.step = 2 :=
  RadixTrace.stepWords_cases _

/-- The two incoming registers of a candidate. Only a complete prefix may be read. -/
def prefixAt (p : Params) (f : Tape) (stop a : ℕ) : Prefix :=
  if a+p.step ≤ stop then (f a,if p.step = 2 then f (a+1) else 0) else (0,0)

/-- The instructions and the scalar script consume the same prefix. -/
structure Binding (p : Params) (s : Stream.Slot ε m μ) : Prop where
  valid : Valid p
  step : s.words = p.step
  ask_eq : ∀ f stop a, s.read ((cursor f stop a).take s.words) =
    ask p (f a,if p.step = 2 then f (a+1) else 0)

variable {b n : ℕ} (pr : Radix 2013265921 b n (Profile.G b) 0)

private theorem from_source {σ c : ℝ} {h : ℕ} {src : Source σ c h}
    (match' : Matches p src) (sc : Scale σ h) (ok : Double.PTX.Supported src)
    (le : stepWords h ≤ m) :
    Binding p (slot src sc ok le) := by
  let := sc.ne
  have step : stepWords h = p.step := by rw [Params.step,← match'.half]
  refine ⟨match'.toValid,step,?_⟩
  intro f stop a
  change Geometric.request src ((cursor f stop a).take (stepWords h)) = _
  rw [match'.request,← step]
  congr 1
  apply Prod.ext
  · exact congrArg f (Nat.add_zero a)
  · simp only [extraWord,stepWords]
    split <;> simp [RadixTrace.cursor_take]

theorem extra_binding :
    Binding (extra b) (RadixTrace.extraSlot pr) :=
  from_source (extra_matches pr.base) _ _ _

theorem lift_binding (v : ZMod 2013265921) :
    Binding (lift b n v) (RadixTrace.liftSlot pr v) :=
  from_source (lift_matches pr v) _ _ _

theorem digit_binding (i : ℕ) (hi : i < n) (x : ℤ) (hx : RadixTrace.Bounded b (i+1) x) :
    Binding (digit b i x) (RadixTrace.digitSlot pr i hi x) :=
  from_source (digit_matches pr i hi x hx) _ _ _

theorem Binding.probe_eq (bind : Binding p s) (f : Tape) (stop k j : ℕ) :
    probe (cursor f stop k) s j = ask p (prefixAt p f stop (k+j*p.step)) := by
  by_cases ok : k+(j+1)*s.words ≤ stop
  · rw [← RadixTrace.request,RadixTrace.request_fit ok,bind.ask_eq,bind.step]
    rw [Nat.succ_mul,bind.step,← Nat.add_assoc] at ok
    rw [prefixAt,ite_eq_left ok]
  · have short := Nat.lt_of_not_ge ok
    rw [← RadixTrace.request,RadixTrace.request_short short]
    rw [Nat.succ_mul,bind.step,← Nat.add_assoc] at ok
    rw [prefixAt,ite_eq_right ok,bind.valid.zero]

theorem Binding.vote (bind : Binding p s) (f : Tape) (stop k j : ℕ) :
    Lanes.active (probe (cursor f stop k) s j) =
      decide (Sum.DecisionFirst.FP.code (verdict p (prefixAt p f stop (k+j*p.step))) ≠ 0) := by
  rw [bind.probe_eq,Trial.vote]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Trial
