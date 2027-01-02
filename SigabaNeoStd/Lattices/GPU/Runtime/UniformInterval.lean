import SigabaNeoStd.Lattices.GPU.Runtime.IntervalTrial
import SigabaNeoStd.Lattices.GPU.Runtime.IntervalEmit

namespace SigabaNeo.Lattices.GPU.Runtime.UniformInterval
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6400000

open Regs Reduction DoubleWord BitOps Sample Runtime.Uniform
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {j k : ℕ}

theorem output (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (r : Accesses P.init M R) (own : ∀ l, v.fmt.owns h.shape i l → W l) :
    ∃ N, Through P t R W M (v.done L i (v.word i)) N (finish v L i) ∧
      v.fmt.complete h.shape v.word P.init M R i N := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have compact := u.viaTail (j:=3) args rfl (bool_lt v.compact)
  have cmp := flag v.compact
  cases c : v.compact
  · obtain ⟨N,run,out⟩ := expand h d c hi r own (t:=t)
    refine ⟨N,Through.chain ?_ run,out⟩
    have take := congrArg some (cmp.trans (decide_eq_true c))
    refine through (path:=.block 3 [.load (L.outAddrs 0),.load v.compact.toNat] (.branch true
      .stop)) (d.code t) ?_
    exact path%[u.output,compact,1,take,rfl,rfl,kept% 21]
  · refine Sample.Format.compactStore (p:=v.fmt) h.shape c hi r own ?_
    intro width bound allow
    have take := congrArg some (cmp.trans (decide_eq_false (by simp [c])))
    let after := Word.put M 6 (v.fmt.width*i) v.fmt.width (v.word i)
    have put := storeAt (j:=3) (d.io t) bound width (.inr rfl) allow
      (sp:=.generic) (.inl rfl) M (v.word i)
    refine through (path:=.block 3 [.load (L.outAddrs 0),.load v.compact.toNat] (.branch false
      (.block 3 [.store after] .stop))) (d.code t) ?_
    exact path%[u.output,compact,1,take,2,put,rfl,rfl,kept% 19]

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (r : Accesses P.init M R) (own : ∀ l, v.fmt.owns h.shape i l → W l) :
    ∃ N, Atomic P t target R W M ((v.cycle L).body i) N
        ((v.cycle L).test v.call (plus i v.call.step)) (v.bad i).toNat ∧
      v.fmt.complete h.shape v.word P.init M R i N := by
  obtain ⟨N,run,out⟩ := output h d hi r own (t:=t)
  refine ⟨N,(choose h d hi r).step (run.chain ?_),out⟩
  refine through (path:=.block 2 [] .stop) (d.code t) ?_
  exact path%[2,rfl,rfl,kept% 20]

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct uniformIntervalSampleArt v.value (status v.fmt.work v.bad) := by
  refine Invocation.certify (ntt:=false) uniformIntervalSample_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Sample.cycle (owner:=v.fmt.owner) d rfl (valid v L) h.pos h.limit
    (Sample.Format.total (p:=v.fmt) h.shape)
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.UniformInterval
