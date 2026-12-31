import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Law
import SigabaNeoStd.Lattices.GPU.Trapdoor.Adaptive

/-!
# Reusing the packed output of the key circuit

The answer circuit takes the original key port without re-encoding the
secret or looking at earlier replies. Only the public row and the reply
history enter the policy. Each call has its own uniform bit tape.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Adaptive

open Cslib Cslib.Probability Hardware Gates
open SigabaNeo.Fixed (Env)
open SigabaNeo.Lattices.Trapdoor.MP12 SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {b w : ℕ} (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60)
  (ask : Policy w) (k : ℕ)

def wire (x : Env [.uint (keyWidth w)]) (u : Target) : Env (PreimageInputs w) :=
  .cons (x.get .here) (.cons ⟨coefficients u⟩ .nil)

def circuitAnswer (b : ℕ) (x : Env [.uint (keyWidth w)]) (u : Target) : PMF (Reply w) :=
  ((preimageSample b w).circuit.law (wire x u)).map readPreimageOutput

private def start (ask : Policy w) (k : ℕ) (f : Target → PMF (Reply w)) :
    Option (Public w × Secret w) → PMF (View w)
  | none => PMF.pure none
  | some (a, _) => (run (ask a) f k []).map fun xs ↦ some (a,xs)

def circuitSession (b : ℕ) (ask : Policy w) (k : ℕ) (x : Env [.uint (keyWidth w)]) :
    PMF (View w) :=
  start ask k (circuitAnswer b x) (readKeyOutput x)

def circuits (b : ℕ) (ask : Policy w) (k : ℕ) : PMF (View w) :=
  ((trapdoorSample b w).circuit.law .nil).bind (circuitSession b ask k)

private theorem feed_key {r : ByteArray} {a : Public w} {t : Secret w}
    (e : Layout.trapGen b w r = some (a,t)) (u : Target) :
    wire (keyOutput b w r) u = preimageInput (some (a,t)) u := by
  rw [keyOutput, e]
  rfl

private theorem answer_eq {v : ByteArray} {a : Public w} {t : Secret w}
    (valid : Generated b a t) (e : Layout.trapGen b w v = some (a,t)) :
    circuitAnswer b (keyOutput b w v) = answer valid := by
  funext u
  rw [circuitAnswer, feed_key e, preimageSample_law valid, answer, Layout.output_distribution]

private theorem start_eq {f : Target → PMF (Reply w)} (v : ByteArray)
    (hf : ∀ {a : Public w} {t : Secret w} (e : Layout.trapGen b w v = some (a,t)),
      f = answer (Layout.trapGen_correct hb hc hw e).1) :
    start ask k f (Layout.trapGen b w v) = session hb hc hw ask k v := by
  unfold session
  split
  · rename_i e
    exact congrArg (start ask k f) e
  · rename_i a t e
    exact (congrArg (start ask k f) e).trans
      (congrArg (fun z ↦ (run (ask a) z k []).map fun xs ↦ some (a,xs)) (hf e))

theorem session_eq (v : ByteArray) :
    circuitSession b ask k (keyOutput b w v) = session hb hc hw ask k v :=
  (congrArg (start ask k (circuitAnswer b (keyOutput b w v))) (keyOutput_read hb hc hw v)).trans
    (start_eq hb hc hw ask k v (f := circuitAnswer b (keyOutput b w v))
      (fun e ↦ answer_eq (Layout.trapGen_correct hb hc hw e).1 e))

private theorem wire_law {α β γ : Type} {p : PMF α} {q : PMF β} {f : α → β}
    {g : β → PMF γ} {a : α → PMF γ} (hq : p.map f = q) (ha : ∀ r, g (f r) = a r) :
    q.bind g = p.bind a :=
  (congrArg (fun z : PMF β ↦ z.bind g) hq.symm).trans
    ((PMF.bind_map ..).trans (congrArg (PMF.bind p) (funext ha)))

theorem circuits_eq : circuits b ask k = real hb hc hw ask k :=
  wire_law (g := circuitSession b ask k) (a := session hb hc hw ask k)
    (trapdoorSample_distribution b hw .nil) (session_eq hb hc hw ask k)

include hb hc hw in
theorem circuits_close (hk : k ≤ 2^20) :
    CloseTo (circuits b ask k) (ideal b ask k) (ENNReal.ofReal (1/2^128)) := by
  rw [circuits_eq hb hc hw]
  exact close_many hb hc hw ask k hk

end

end SigabaNeo.Lattices.GPU.Trapdoor.Adaptive
