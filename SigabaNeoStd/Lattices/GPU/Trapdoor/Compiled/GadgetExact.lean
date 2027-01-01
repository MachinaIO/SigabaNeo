import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetQuick
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTiePack

/-!
# Only the winning lane performs an exact comparison

The three loads depend only on the tape, so they can run after
other draws or digit writes. The comparator changes private memory
and restores every register needed for the final shuffle.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

open Entry (Params Id machine lane coeff Active)
open LiftFix (lo)
open Distance.Trace (enter push)
open Sum.DecisionFirst.FP (look_mem)

namespace Draw

variable {p : Params} {t : Id p} {R : WriteSet} {M N : Mem} {s : Thread} {ρ : SymRegs}
  {f : ℕ → Trial.Prefix} {k c w n : ℕ} {b : Bool} {d : Draw p}

open Scalar
open Choice (FiniteLane)

/-- A lane that reads the launch only on the coin tape also runs on a memory
that agrees with the launch there. -/
private theorem onTape {a z : Thread}
    (coinRead : ∀ i l, p.coins.field 8 i l → R l)
    (agree : ∀ i l, p.coins.field 8 i l → (machine p).init l = M l)
    (run : Lane (machine p) t (fun l => ∃ i, p.coins.field 8 i l) (machine p).init M a z
      blank) :
    Lane (machine p) t R M M a z blank :=
  Spec.inputs
    (run.toSpec (x := ⟨fun _ => a,M⟩) (y := ⟨fun _ => z,M⟩) rfl rfl
      (fun l hl => by
        obtain ⟨i,hi⟩ := hl
        exact (agree i l hi).symm)
      (fun _ hl => hl.elim))
    (fun l hl => by
      obtain ⟨i,hi⟩ := hl
      exact coinRead i l hi)

theorem exactLane (d : Draw p) (f : ℕ → Trial.Prefix) (tape : Compiled.Tape)
    (ht : coeff t = k) (hl : lane t = w) (a : Active t) (hw : w < 8)
    (h : d.Sent f c w t s) (tie : Trial.verdict d.param (f w) = none)
    (room : d.next c w+3 ≤ Read.stop p) (data : Read.Tape p tape)
    (coinRead : ∀ i l, p.coins.field 8 i l → R l)
    (agree : ∀ i l, p.coins.field 8 i l → (machine p).init l = M l)
    (scratch : ∀ l, Depot.whole Exact.site.f t l → R l) :
    let x := Trial.params d.param (f w) (tieWords tape t (d.next c w))
    FiniteLane (machine p) t R M (Resolve.after Exact.site.f t x M) s
      (d.Ready f k w (d.next c w+3) (Resolve.accept x) t) (Depot.whole Exact.site.f t) := by
  subst hl
  have code := codes_tie (d := d) tie
  obtain ⟨y,l,hy⟩ := route (R := R) (M := M) (N := M) hw (by omega) h (.inr code)
  rw [ite_eq_right (show d.codes f (lane t) ≠ 1 by omega),ite_eq_left room,
    ite_eq_left rfl] at hy
  obtain ⟨z,m,hz⟩ := loadCoin (R := fun l => ∃ i, p.coins.field 8 i l) (N := M)
    a data (fun i _ hi => ⟨i,hi⟩) room hy
  have run := compare (M := M) room tie hz scratch
  refine FiniteLane.before l (FiniteLane.before (onTape coinRead agree m) (run.map ?_))
  intro u hu
  exact finish (s := z) (pc := 559) hw ht room (hz.sub (Live.sub (by live))) hu.safe
    hu.line (by rw [flags_winner]; exact hu.operand) hu.moved hu.kept

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
