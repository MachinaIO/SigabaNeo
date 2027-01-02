import SigabaNeoStd.Lattices.GPU.Runtime.BasisBoot
import SigabaNeoStd.Lattices.GPU.Runtime.BasisExact
import SigabaNeoStd.Lattices.GPU.Runtime.BasisWeighted
import SigabaNeoStd.Lattices.GPU.Runtime.BasisRound
import SigabaNeoStd.Lattices.GPU.Runtime.BasisOutput

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8400000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

/-! All conversion modes and both input/output widths share this entry.
No representative group, modulus, degree or array length is selected
when proving the decoded launch. -/

theorem compute (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.limbs) (r : Ready v P i M) :
    Through P t (v.access i) W M (v.turn L i k) M (v.resultAt L i k) := by
  refine (chooseTarget d hk r.source).chain ?_
  by_cases round : v.mode = 3
  · exact roundedTarget h d hi hk round r
  · refine (chooseScale h d round).chain (Through.chain ?_ (finishScale h d hk round r.source))
    cases weighted : v.weighted with
    | false => exact exactScale h d hi hk weighted r
    | true => exact weightedScale h d hi hk weighted r.source

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (r : Accesses P.init M (v.access i)) :
    ∃ N, Through P t (v.access i) (v.own i) M ((v.cycle L).body i) N
      ((v.cycle L).test v.call (plus i v.call.step)) ∧ Storage.Outputs v.call v.owner v.value i N := by
  obtain ⟨A,run,ready⟩ := convert (t:=t) h d hi r
  have init : WrittenBelow v P i 0 A := ⟨ready,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  have step : ∀ k < v.limbs, ∀ N, WrittenBelow v P i k N →
      ∃ Z, Through P t (v.access i) (v.own i) N (v.turn L i k) Z (v.turn L i (k+1)) ∧
        WrittenBelow v P i (k+1) Z := by
    intro k hk N w
    exact ⟨_,(compute h d hi hk w.1).chain (saveTarget h d hi hk w),writtenNext h hk w⟩
  obtain ⟨N,path,out⟩ := loopMemory (P:=P) (t:=t) (R:=v.access i) (W:=v.own i)
    (v.turn L i) (WrittenBelow v P i) (Nat.zero_le v.limbs) init (fun _ _ hk => step _ hk)
  have last : v.turn L i v.limbs = v.exitRow L i := by simp [Input.turn]
  rw [last] at path
  exact ⟨N,(position h d hi).chain (run.chain ((openTargets h d).chain (path.chain (finish d)))),
    outputs h out⟩

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct basisArt v.value := by
  refine Invocation.certify (ntt:=false) basis_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Storage.complete d rfl (valid v L) h.pos h.limit h.owner (separate h)
    (fun _ _ _ => boot h d) (fun _ _ hi _ => body h d hi)


end SigabaNeo.Lattices.GPU.Runtime.Basis
