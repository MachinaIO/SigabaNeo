import SigabaNeoStd.Lattices.GPU.Runtime.ResidueTrial

namespace SigabaNeo.Lattices.GPU.Runtime.UniformResidue
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000

open Regs Reduction DoubleWord BitOps Sample Runtime.Uniform
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {j n : ℕ}

def owns (v : Input) := (Jobs.gather (p:=v.call) id (fun _ h => h)).owns

theorem store (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M (v.done L i (v.value i))
      (Word.put M 6 (v.s.width*i) v.s.width (v.value i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  let after := Word.put M 6 (v.s.width*i) v.s.width (v.value i)
  have u := source (d.io t) r
  have save (j : ℕ) (w : v.s.width = 2^j) (b : j = 2 ∨ j = 3) :=
    storeAt (d.io t) hi w b own (sp:=.generic) (.inl rfl) M (v.value i)
  rw [Input.done,Input.cycle]
  split
  · rename_i w
    have put := save 2 w (.inl rfl)
    refine through (path:=.block 6 [.load (L.outAddrs 0),.store after] .stop) (d.code t) ?_
    exact path%[u.output,2,put,2,rfl,rfl,kept% 14]
  · rename_i w
    have put := save 3 (h.shape.width.resolve_left w) (.inr rfl)
    refine through (path:=.block 6 [.load (L.outAddrs 0),.store after] .stop) (d.code t) ?_
    exact path%[u.output,2,put,2,rfl,rfl,kept% 14]

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (own : ∀ l, owns v i l → W l) :
    ∃ N, Atomic P t target R W M ((v.cycle L).body i) N
        ((v.cycle L).test v.call (plus i v.call.step)) (v.bad i).toNat ∧
      Emitted v.call v.value P.init M R (owns v i) (fun k => k < v.call.count ∧ id k = i) N := by
  have allow : ∀ l, bytes 6 (v.s.width*i) v.s.width l → owns v i l :=
    fun _ w => ⟨i,hi,rfl,w⟩
  have init : Emitted v.call v.value P.init M R (owns v i) (fun _ => False) M :=
    Emitted.empty r (fun _ => id)
  exact ⟨_,(choose h d hi r).step (store h d hi r (fun l w => own l (allow _ w))),
    init.put hi allow rfl (fun _ a => .inl a.2)⟩

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct uniformResidueSampleArt v.value (status v.s.count v.bad) := by
  refine Invocation.certify (ntt:=false) uniformResidueSample_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.shape.count fits ?_
  intro P L d
  exact Sample.cycle (owner:=id) d rfl (valid v L) h.shape.count h.shape.bound (fun _ h => h)
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.UniformResidue
