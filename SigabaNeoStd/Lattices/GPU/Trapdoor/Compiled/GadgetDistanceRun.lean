import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDistanceSites

/-!
# Execution of the common distance calculation
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Distance
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open LiftFix (lo)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {z f : ℤ} {D rem base w : ℕ}

theorem trace (hc : (P.env t).code = (kernel base w).body)
    (safe : s.fault = false) (line : s.pc = 364)
    (cand : s.regs 279 = some (lo z)) (centre : s.regs 223 = some (lo f))
    (denom : s.regs 311 = some D)
    (low : s.regs 225 = some rem) (high : s.regs 229 = some 0)
    (hx : -2^63 ≤ z - f ∧ z - f < 2^63) (hD : D < 2^63) (hr : rem < D) :
    Trace P t R M N written s 396
      [(335,distance (z - f) D rem % 2^64),(336,distance (z - f) D rem / 2^64)] :=
  (Trace.start written (holds safe line (by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> assumption))).more hc 32 rfl (yields hx hD hr)

theorem run {γ : SymRegs} (hc : (P.env t).code = (kernel base w).body)
    (hγ : ∀ e ∈ γ, written e.1 = false) (hs : Abs s 364 γ)
    (cand : s.regs 279 = some (lo z)) (centre : s.regs 223 = some (lo f))
    (denom : s.regs 311 = some D)
    (low : s.regs 225 = some rem) (high : s.regs 229 = some 0)
    (hx : -2^63 ≤ z - f ∧ z - f < 2^63) (hD : D < 2^63) (hr : rem < D) :
    ∃ e, Lane P t R M N s e blank ∧
      Abs e 396 ((335,UInt64.ofNat (distance (z - f) D rem % 2^64))::
        (336,UInt64.ofNat (distance (z - f) D rem / 2^64))::γ) :=
  (trace hc hs.1 hs.2.1 cand centre denom low high hx hD hr).abs (distance_low_lt _ _ _)
    (lt_trans (distance_high_lt hx hD hr) (by decide)) hγ hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Distance
