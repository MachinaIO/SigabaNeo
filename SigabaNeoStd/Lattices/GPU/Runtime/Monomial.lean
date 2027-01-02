import SigabaNeoStd.Lattices.GPU.Runtime.MonomialExponent
import SigabaNeoStd.Lattices.GPU.Runtime.MonomialPower
import SigabaNeoStd.Lattices.GPU.Runtime.MonomialCoeff

namespace SigabaNeo.Lattices.GPU.Runtime.Monomial
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3900000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M ((v.cycle L).body i) (Word.put M 6 (v.s.width*i) v.s.width (v.value i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  have u := source (d.io t) r
  let after := Word.put M 6 (v.s.width*i) v.s.width (v.value i)
  have compute : Through P t R W M (modes v L i) M (finalValue v L i) := by
    cases ev : v.eval
    · exact coeff h d hi r ev
    · exact eval h d hi r ev
  refine (select h d hi r).chain (compute.chain ?_)
  have w := isFour h.shape.width_lt
  rcases h.shape.width with width|width
  · have take := congrArg some (w.trans (decide_eq_true width))
    have put := storeAt (d.io t) hi (j:=2) width (.inl rfl) own
      (sp:=.generic) (.inl rfl) M (v.value i)
    refine through (path:=.block 2 [.load (L.outAddrs 0)] (.branch true (.block 3 [.store after]
      (.branch true (.block 2 [] .stop))))) (d.code t) ?_
    exact path%[u.output,1,take,2,put,rfl,2,rfl,rfl,kept% 22]
  · have take := congrArg some (w.trans (decide_eq_false (by omega)))
    have put := storeAt (d.io t) hi (j:=3) width (.inr rfl) own
      (sp:=.generic) (.inl rfl) M (v.value i)
    refine through (path:=.block 2 [.load (L.outAddrs 0)] (.branch false (.branch true
      (.block 5 [.store after] .stop)))) (d.code t) ?_
    exact path%[u.output,1,take,rfl,2,put,2,rfl,rfl,kept% 22]

/-- Every interleaving computes the monomial action on all polynomials and CRT limbs. -/
theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct multiplyMonomialArt v.value := by
  refine Invocation.certify (ntt:=false) multiplyMonomial_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Cycle.linear d rfl (valid v L) h.pos h.limit rfl (fun _ _ => rfl)
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.Monomial
