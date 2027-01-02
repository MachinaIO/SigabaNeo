import SigabaNeoStd.Lattices.GPU.Runtime.IntegerBoot
import SigabaNeoStd.Lattices.GPU.Runtime.IntegerClear
import SigabaNeoStd.Lattices.GPU.Runtime.IntegerStart
import SigabaNeoStd.Lattices.GPU.Runtime.IntegerReconstruct
import SigabaNeoStd.Lattices.GPU.Runtime.IntegerPublish

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 9500000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

/-! Execution of the entry extracted from the shipped runtime image. The
output is little endian, truncated to the requested word count. The
decoder supports an arbitrary positive plaintext modulus that fits in
the record. The two address modes share the same reconstruction. -/

theorem extract (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (ok : v.pos i < v.s.degree) (r : Accesses P.init M (v.access i)) (o : words v M i 0) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.converting L i) N (v.exitRow L i) ∧
      words v N i (v.magnitude i) := by
  obtain ⟨A,path,s,src,zero⟩ := convert (t:=t) h d hi ok r o
  rw [Input.magnitude,ite_eq_left ok]
  cases mode : v.decode with
  | false =>
    obtain ⟨N,tail,out⟩ := expand (t:=t) h d hi mode ⟨s,src⟩ zero
    exact ⟨N,path.chain tail,out⟩
  | true =>
    obtain ⟨N,tail,out⟩ := decode (t:=t) h d hi mode ⟨s,src⟩ zero
    exact ⟨N,path.chain tail,out⟩

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (r : Accesses P.init M (v.access i)) :
    ∃ N, Through P t (v.access i) (v.own i) M ((v.cycle L).body i) N
      ((v.cycle L).test v.call (plus i v.call.step)) ∧ Storage.Outputs v.call v.owner v.value i N := by
  obtain ⟨A,path,o⟩ := clear (t:=t) h d hi r
  have u := Storage.fresh path rfl r
  have enter := path.chain (select h d hi u)
  by_cases ok : v.pos i < v.s.degree
  · obtain ⟨N,tail,out⟩ := extract (t:=t) h d hi ok u o
    exact ⟨N,enter.chain ((prepare h d hi ok u).chain (tail.chain (finish d))),outputs v i out⟩
  · refine ⟨A,enter.chain ((invalid h d ok).chain (finish d)),outputs v i ?_⟩
    rw [Input.magnitude,ite_eq_right ok];exact o

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct integersArt v.value := by
  refine Invocation.certify (ntt:=false) integers_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Storage.complete d rfl (valid v L) h.pos h.limit h.owner h.separate
    (fun _ _ _ => boot h d) (fun _ _ hi _ => body h d hi)


end SigabaNeo.Lattices.GPU.Runtime.Integers
