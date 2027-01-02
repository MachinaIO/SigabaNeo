import SigabaNeoStd.Lattices.GPU.Runtime.ScaleLoop

namespace SigabaNeo.Lattices.GPU.Runtime.Scale
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8800000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

def word (v : Input) (i : ℕ) :=
  Wide.scale (v.s.atWord v.x i) (v.factor i) (v.s.q i)

theorem word_eq (h : Valid v) (i : ℕ) : word v i = v.value i := by
  have q := h.shape.q i
  have scalar_lt : v.factor i < B := by
    rw [Input.factor];split
    · exact v.data.fits _
    · exact (Multiword.below v.data 0 v.words q.1).trans_le q.2
  exact Wide.scale_eq (h.shape.at_lt _ _) scalar_lt q.1 q.2

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M ((v.cycle L).body i) (Word.put M 6 (v.s.width*i) v.s.width (word v i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  have u := source (d.io t) r
  let after := Word.put M 6 (v.s.width*i) v.s.width (word v i)
  refine (scalar h d hi r).chain ((factor h d r).chain ?_)
  rcases h.shape.width with w|w
  · simp only [Input.cycle,ready,ite_eq_left w]
    have read := u.readAt (v:=v.s.matrix v.x) 1 rfl hi (j:=2) w (by decide)
    have put := storeAt (d.io t) hi (j:=2) w (.inl rfl) own
      (sp:=.generic) (.inl rfl) M (word v i)
    refine through (path:=.block 96 [.load (L.inAddrs 1),.load (v.s.atWord v.x i),.store after]
      .stop) (d.code t) ?_
    exact path%[1,u.input 1,3,read,87,put,2,rfl,rfl,kept% 12]
  · simp only [Input.cycle,ready,ite_eq_right (show v.s.width ≠ 4 by omega)]
    have read := u.readAt (v:=v.s.matrix v.x) 1 rfl hi (j:=3) w (by decide)
    have put := storeAt (d.io t) hi (j:=3) w (.inr rfl) own
      (sp:=.generic) (.inl rfl) M (word v i)
    refine through (path:=.block 96 [.load (L.inAddrs 1),.load (v.s.atWord v.x i),.store after]
      .stop) (d.code t) ?_
    exact path%[1,u.input 1,3,read,87,put,2,rfl,rfl,kept% 12]

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct matrixScaleArt v.value := by
  refine Invocation.certify (ntt:=false) matrixScale_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Cycle.linear d rfl (valid v L) h.pos h.limit rfl (fun i _ => word_eq h i)
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.Scale
