import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Preimage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Host

/-!
# Exact and statistical laws of the preimage circuit

The first identity is for every input tape. The second compares the
entire port, including the failure bit, before reading signed words.
Uniform bytes and the Fixed bit tape are related by the same packing
as in key generation.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability Hardware Gates
open SigabaNeo.Fixed (Env Subcircuit)
open SigabaNeo.Lattices.Trapdoor.MP12 SigabaNeo.Lattices.Trapdoor.MP12.Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

variable {b w : ℕ} {pub : Public w} {t : Secret w} (h : Generated b pub t) (u : Target)

theorem preimageSample_read (r : BitVec (preimageSample b w).circuit.coins) :
    readPreimageOutput ((preimageSample b w).circuit.run (preimageInput (some (pub,t)) u) r) =
      Layout.samplePre h u (tapeBytes (r.cast (preimageSample_coins b w)).toFin) := by
  rw [← preimageSample_correct h u, preimageOutput_read]

include h in
theorem preimageSample_valid (r : BitVec (preimageSample b w).circuit.coins)
    {x : Generated.Coordinates w}
    (hx : readPreimageOutput ((preimageSample b w).circuit.run
      (preimageInput (some (pub,t)) u) r) = some x) :
    (∑ i, pub i * readMod (ι := Fin 136 ⊕ Fin w) (N := 1024) 2013265921 x i = u) ∧
      ∀ i, |x i| < 2^63 := by
  rw [preimageSample_read h] at hx
  exact Layout.samplePre_correct h u hx

private theorem map_tape {n m : ℕ} {α : Type} {f : ByteArray → α} {g : BitVec n → α}
    (hc : n = 8*m) (hr : ∀ r : BitVec n, f (tapeBytes (r.cast hc).toFin) = g r) :
    (uniformCoinBytes m).map f = SigabaNeo.Fixed.law n (fun r ↦ g (BitVec.ofFin r)) := by
  subst n
  rw [tapeBytes_map]
  exact congrArg (SigabaNeo.Fixed.law (8*m)) (funext fun r ↦ hr (BitVec.ofFin r))

theorem preimageSample_distribution :
    (uniformCoinBytes (preimageBytes b w)).map (preimageOutput ∘ Layout.output h u) =
      (preimageSample b w).circuit.law (preimageInput (some (pub,t)) u) :=
  map_tape (f := preimageOutput ∘ Layout.output h u)
    (g := (preimageSample b w).circuit.run (preimageInput (some (pub,t)) u))
    (preimageSample_coins b w) (preimageSample_correct h u)

/-- The device callback can request fresh tapes only on demand. Even the
joint law of the abort bit and all signed words stays unchanged. -/
theorem preimageSample_stream :
    (Host.samplePre h u).map (preimageOutput ∘ Layout.encode) =
      (preimageSample b w).circuit.law (preimageInput (some (pub,t)) u) := by
  rw [Host.on_demand, PMF.map_comp]
  exact preimageSample_distribution h u

theorem preimageSample_law :
    ((preimageSample b w).circuit.law (preimageInput (some (pub,t)) u)).map
      (readPreimageOutput (w := w)) = samplePreLaw h u := by
  rw [← preimageSample_distribution h u, PMF.map_comp, ← Layout.samplePre_distribution h u]
  exact congrArg (fun f ↦ (uniformCoinBytes (preimageBytes b w)).map f)
    (funext (preimageOutput_read h u))

theorem preimageSample_page :
    (uniformCoinBytes (preimageBytes b w)).map
        (SigabaNeo.Fixed.result ∘ preimageOutput ∘ Layout.output h u) =
      SigabaNeo.Fixed.law (preimageSample b w).circuit.coins (fun r ↦
        (preimageSample b w).page.body.eval (SigabaNeo.Fixed.bindings
          (preimageInput (some (pub,t)) u) (preimageSample b w).page.args
          (preimageSample b w).circuit.coins r)) := by
  rw [SigabaNeo.Fixed.Page.distribution, ← preimageSample_distribution h u, PMF.map_comp]

include h in
theorem preimageSample_hides {t' : Secret w} (h' : Generated b pub t') :
    CloseTo ((preimageSample b w).circuit.law (preimageInput (some (pub,t)) u))
      ((preimageSample b w).circuit.law (preimageInput (some (pub,t')) u))
      (ENNReal.ofReal (1/2^148)) := by
  rw [← preimageSample_distribution h u, ← preimageSample_distribution h' u]
  simpa only [PMF.map_comp] using (Layout.output_hides h u h').map (preimageOutput (w := w))

end SigabaNeo.Lattices.GPU.Trapdoor
