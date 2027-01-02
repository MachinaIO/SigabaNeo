import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteSteps

/-! # All runtime round counts, proposal quotas and tie budgets -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 4800000


variable {p : Plan} {heap : List Alloc} {M N : Mem} {x : State p.Id} {s z : Thread}
  {u : p.Id} {a : Round p} {i j k n : ℕ} {r : Round.Result} {tape : WordTape} {l : Loc}
  {R W : WriteSet}


variable {cap : ℕ} {report : p.Id → ℕ} {H J : (p.Id → Thread) → Prop}


namespace Round

/-- A round consumes one proposal per lane, even in the final partial row.
A ballot that would exceed the suffix budget contributes no samples. -/
theorem allRounds {a : Round p} {j n : ℕ} {M : Mem}
    (f : Input p heap a.tape M) (v : a.Valid) (hk : a.row < 2*p.blocks)
    (le : j ≤ a.made) (fuel : a.index+n+1 = p.s.sampling.whiteRounds)
    (out : p.Filled M a.row a.made (run (n+1) a))
    (hr : Report p cap report a.row (run (n+1) a).status) :
    Settled p heap cap report a.row j M (a.waiting heap j M) := by
  refine first f v hk le ?_
  rw [run] at out hr
  by_cases bad : p.s.sampling.whiteTies < a.spent
  · rw [ite_eq_left bad] at out hr
    exact noRoom f v hk bad out hr
  rw [ite_eq_right bad] at out hr
  have room := not_lt.mp bad
  refine resolve f v hk room ?_
  intro N eq
  have nextIn := f.carry eq
  have data := out.carry eq
  have saved := ballotStores nextIn v hk data
  by_cases full : p.need a.row ≤ a.count
  · rw [ite_eq_left full] at hr
    refine (finishRow (M:=N) (heap:=heap) (j:=a.made) hr).map ?_
    intro y hy
    have g := saved y hy
    rw [Plan.complete full] at g
    apply LaneSet.map g
    intro t s _ h
    change Scalar.Live s (a.post t) at h
    rw [post,ite_eq_left full] at h
    exact h
  have need := not_le.mp full
  rw [ite_eq_right full] at data hr
  have more := filled_next data
  cases n with
  | zero =>
    have last : ¬a.index+1 < p.s.sampling.whiteRounds := by omega
    refine (failRow nextIn hk v.count.1 need more hr).map ?_
    intro y hy
    apply LaneSet.map (saved y hy)
    intro t s _ h
    change Scalar.Live s (a.post t) at h
    rw [post,ite_eq_right full,ite_eq_right last] at h
    exact h
  | succ n =>
    have again : a.index+1 < p.s.sampling.whiteRounds := by omega
    have nextValid := v.next room need again
    have nextFuel : a.next.index+n+1 = p.s.sampling.whiteRounds := by simp only [next]; omega
    refine (allRounds (a:=a.next) nextIn nextValid hk v.count.1 nextFuel more hr).map ?_
    intro y hy
    apply LaneSet.map (saved y hy)
    intro t s _ h
    change Scalar.Live s (a.post t) at h
    rw [post,ite_eq_right full,ite_eq_left again] at h
    exact h
termination_by n

end Round


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
