import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTieReadSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetResolveRun

/-!
# The eleven arguments of the exact comparison and the updated cursor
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
open White.Offer (lead)
open White.Candidate (bucketOf)
open SigabaNeo.Lattices.Trapdoor.MP12 Stream

variable {tape : Compiled.Tape} {z : Thread}

private theorem held {n pc v : ℕ} {σ : SymRegs} {e : Env Reg Loc} (hz : Abs z pc σ)
    (hl : look σ n = some (u v)) (lt : v < 2^64) : z.val e (.reg n) = some v :=
  (hz.2.2 n _ hl).trans (congrArg some (toNat_ofNat_lt lt))

theorem arguments (tie : Trial.verdict d.param (f (lane t)) = none)
    (hz : Abs z 559 (d.packed f n tape t)) :
    ∀ i < 11, z.val ((machine p).env t) (Exact.site.pack.src i) =
      some (Trial.params d.param (f (lane t)) (tieWords tape t n) i) := by
  let r := f (lane t)
  have leadEq : (lead r.1.val).val = r.1.val/2^38 :=
    (White.Offer.lead_val r.1.isLt).trans (d.valid.prefix_eq tie)
  have high : Trial.distance d.param r / 2^64 < 2^64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact d.valid.distance_lt r
  intro i hi
  interval_cases i
  · exact held (n := 279) hz rfl (Hint.lo_lt (Trial.value d.param r))
  · exact held (n := 294) hz rfl ((White.Candidate.bucketOf_le r.1.val).trans_lt (by decide))
  · exact (held (n := 293) (v := (lead r.1.val).val) (e := (machine p).env t)
      hz rfl ((lead r.1.val).isLt.trans (by decide))).trans (congrArg some leadEq)
  · exact held (n := 335) hz rfl (Nat.mod_lt (Trial.distance d.param r) (by decide : 0 < 2^64))
  · exact held (n := 336) hz rfl high
  · exact held (n := 468) hz rfl (d.valid.first.2.trans (by decide))
  · exact held (n := 465) hz rfl (d.valid.second.2.trans (by decide))
  · exact held (n := 466) hz rfl (d.valid.width.trans_lt (by decide))
  · exact held (n := 474) hz rfl (Read.row t tape n).isLt
  · exact held (n := 480) hz rfl (Read.row t tape (n+1)).isLt
  · exact held (n := 486) hz rfl (Read.row t tape (n+2)).isLt

theorem compare (room : n+3 ≤ Read.stop p) (tie : Trial.verdict d.param (f (lane t)) = none)
    (hz : Abs z 559 (d.packed f n tape t)) (scratch : ∀ l, Depot.whole Exact.site.f t l → R l) :
    let x := Trial.params d.param (f (lane t)) (tieWords tape t n)
    FiniteLane (machine p) t R M (Resolve.after Exact.site.f t x M) z
      (Exact.Result (Resolve.accept x) (n+3) z) (Depot.whole Exact.site.f t) := by
  have bound : Read.stop p ≤ 2184 := column_le p.base d.ready.width
  have side : z.regs 459 = some (n+3) := (hz.2.2 459 (u (n+3)) rfl).trans
    (congrArg some (toNat_ofNat_lt (by omega)))
  exact Exact.resolve (base := p.base) (w := p.width) (lanes := 64) (gx := p.blocks)
    (gy := 1) (gz := 1) (args := p.args) (heap := p.heap) (u := t)
    side (d.valid.bounds tie) hz.1 hz.2.1 (arguments tie hz) scratch

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
