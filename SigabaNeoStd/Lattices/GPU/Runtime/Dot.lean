import SigabaNeoStd.Lattices.GPU.Runtime.DotStart

namespace SigabaNeo.Lattices.GPU.Runtime.Dot
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 9500000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

variable {k : ℕ}

theorem check (h : Valid v) (hk : k < v.s.cols) :
    IntOp.taken (IntOp.ltU 64 (plus k 1) v.s.cols) = decide (k+1 < v.s.cols) := by
  have b : k+1 < B := Nat.lt_of_le_of_lt hk h.shape.small.2.1
  rw [inc b,IntOp.lt_branch b h.shape.small.2.1]

theorem narrow (h : Valid v) (d : Device v.call P L code)
    (hi : i < v.size) (hk : k < v.s.cols) (r : Accesses P.init M R)
    (w : v.s.width = 4) :
    Through P t R W M (running v L i k) M (head v L i (k+1)) := by
  have u := source (d.io t) r
  have val := congrArg some (narrow_step h w i k)
  have s := inc (show k+1 < B from Nat.lt_of_le_of_lt hk h.shape.small.2.1)
  have step := congrArg some s
  have cmp := check h hk
  have left := readX h hi hk u (j:=2) w (by decide)
  rw [running,ite_eq_left w]
  by_cases more : k+1 < v.s.cols
  · have take := congrArg some (cmp.trans (decide_eq_true more))
    rw [head,ite_eq_left more,running,ite_eq_left w]
    by_cases sc : v.scalar = false
    · have poly := congrArg some ((flag v.scalar).trans (decide_eq_true sc))
      have right := readY h i hk u sc (j:=2) w (by decide)
      refine through (path:=.block 7 [.load (v.a i k)] (.branch true
        (.block 90 [.load (L.inAddrs 1),.load (v.b i k)] (.branch true .stop)))) (d.code t) ?_
      exact path%[5,left,1,poly,2,u.input 1,3,right,83,take,rfl,rfl,step,rfl,rfl,rfl,rfl,val,
        kept% 18]
    · have poly := congrArg some ((flag v.scalar).trans (decide_eq_false sc))
      have sc : v.scalar = true := by simpa using sc
      have right := readScalar i hk u sc
      refine through (path:=.block 7 [.load (v.a i k)] (.branch false
        (.block 5 [.load (L.inAddrs 1),.load (v.b i k)] (.branch true (.block 83 [] (.branch true
        .stop)))))) (d.code t) ?_
      exact path%[5,left,1,poly,u.input 1,3,right,rfl,83,take,rfl,rfl,step,rfl,rfl,rfl,rfl,val,
        kept% 18]
  · have take := congrArg some (cmp.trans (decide_eq_false more))
    rw [head,ite_eq_right more]
    by_cases sc : v.scalar = false
    · have poly := congrArg some ((flag v.scalar).trans (decide_eq_true sc))
      have right := readY h i hk u sc (j:=2) w (by decide)
      refine through (path:=.block 7 [.load (v.a i k)] (.branch true
        (.block 90 [.load (L.inAddrs 1),.load (v.b i k)] (.branch false (.branch true
        .stop))))) (d.code t) ?_
      exact path%[5,left,1,poly,2,u.input 1,3,right,83,take,rfl,rfl,rfl,val,kept% 15]
    · have poly := congrArg some ((flag v.scalar).trans (decide_eq_false sc))
      have sc : v.scalar = true := by simpa using sc
      have right := readScalar i hk u sc
      refine through (path:=.block 7 [.load (v.a i k)] (.branch false
        (.block 5 [.load (L.inAddrs 1),.load (v.b i k)] (.branch true (.block 83 [] (.branch false
        (.branch true .stop))))))) (d.code t) ?_
      exact path%[5,left,1,poly,u.input 1,3,right,rfl,83,take,rfl,rfl,rfl,val,kept% 15]

theorem scalar (h : Valid v) (d : Device v.call P L code)
    (hi : i < v.size) (hk : k < v.s.cols) (r : Accesses P.init M R)
    (w : v.s.width = 8) (sc : v.scalar = true) :
    Through P t R W M (running v L i k) M (head v L i (k+1)) := by
  have u := source (d.io t) r
  have val := congrArg some (step_eq h i k)
  have s := inc (show k+1 < B from Nat.lt_of_le_of_lt hk h.shape.small.2.1)
  have step := congrArg some s
  have cmp := check h hk
  have left := u.genericAt (v:=v.s.matrix v.x) 0 rfl (h.left hi hk) (j:=3) w (by decide)
  have right := readScalar i hk u sc
  have px := congrArg some (ptrX_succ v L i k)
  have py := congrArg some (ptrY_succ L k)
  rw [running,ite_eq_right (show v.s.width ≠ 4 by omega),ite_eq_left sc]
  by_cases more : k+1 < v.s.cols
  · have take := congrArg some (cmp.trans (decide_eq_true more))
    rw [head,ite_eq_left more,running,ite_eq_right (show v.s.width ≠ 4 by omega),ite_eq_left sc]
    refine through (path:=.block 87 [.load (v.a i k),.load (v.b i k)] (.branch true
      .stop)) (d.code t) ?_
    exact path%[1,left,right,84,take,rfl,rfl,step,px,py,val,kept% 18]
  · have take := congrArg some (cmp.trans (decide_eq_false more))
    rw [head,ite_eq_right more]
    refine through (path:=.block 87 [.load (v.a i k),.load (v.b i k)] (.branch false (.branch true
      .stop))) (d.code t) ?_
    exact path%[1,left,right,84,take,rfl,rfl,rfl,val,kept% 15]

theorem tensor (h : Valid v) (d : Device v.call P L code)
    (hi : i < v.size) (hk : k < v.s.cols) (r : Accesses P.init M R)
    (w : v.s.width = 8) (sc : v.scalar = false) :
    Through P t R W M (running v L i k) M (head v L i (k+1)) := by
  have u := source (d.io t) r
  have val := congrArg some (step_eq h i k)
  have s := inc (show k+1 < B from Nat.lt_of_le_of_lt hk h.shape.small.2.1)
  have step := congrArg some s
  have cmp := check h hk
  have left := readX h hi hk u (j:=3) w (by decide)
  have right := readY h i hk u sc (j:=3) w (by decide)
  rw [running,ite_eq_right (show v.s.width ≠ 4 by omega),ite_eq_right (by simp [sc])]
  by_cases more : k+1 < v.s.cols
  · have take := congrArg some (cmp.trans (decide_eq_true more))
    rw [head,ite_eq_left more,running,ite_eq_right (show v.s.width ≠ 4 by omega),ite_eq_right (by simp [sc])]
    refine through (path:=.block 93 [.load (v.a i k),.load (v.b i k)] (.branch true
      .stop)) (d.code t) ?_
    exact path%[9,left,right,82,take,rfl,rfl,step,rfl,rfl,rfl,rfl,val,kept% 18]
  · have take := congrArg some (cmp.trans (decide_eq_false more))
    rw [head,ite_eq_right more]
    refine through (path:=.block 93 [.load (v.a i k),.load (v.b i k)] (.branch false
      .stop)) (d.code t) ?_
    exact path%[9,left,right,82,take,rfl,rfl,val,kept% 15]

theorem sum (h : Valid v) (d : Device v.call P L code)
    (hi : i < v.size) (r : Accesses P.init M R) (hk : k ≤ v.s.cols) :
    Through P t R W M (head v L i 0) M (head v L i k) := by
  induction k with
  | zero => exact fun s live => ⟨s,Segment.refl,live⟩
  | succ k ih =>
    refine (ih (Nat.le_of_succ_le hk)).chain ?_
    have b : k < v.s.cols := hk
    rw [head,ite_eq_left b]
    rcases h.shape.width with w|w
    · exact narrow h d hi b r w
    · cases sc : v.scalar
      · exact tensor h d hi b r w sc
      · exact scalar h d hi b r w sc

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.size)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M ((v.cycle L).body i) (Word.put M 6 (v.s.width*i) v.s.width (v.value i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  have u := source (d.io t) r
  let after := Word.put M 6 (v.s.width*i) v.s.width (v.value i)
  have w := isFour h.shape.width_lt
  refine (first h d hi r).chain ((sum h d hi r le_rfl).chain ?_)
  rw [head,ite_eq_right (Nat.lt_irrefl _)]
  rcases h.shape.width with width|width
  · have put := storeAt (d.io t) hi (j:=2) width (.inl rfl) own
      (sp:=.generic) (.inl rfl) M (v.value i)
    have take := congrArg some (w.trans (decide_eq_true width))
    refine through (path:=.block 2 [.load (L.outAddrs 0)] (.branch true (.block 3 [.store after]
      (.branch true (.block 2 [] .stop))))) (d.code t) ?_
    exact path%[u.output,1,take,2,put,rfl,2,rfl,rfl,kept% 16]
  · have put := storeAt (d.io t) hi (j:=3) width (.inr rfl) own
      (sp:=.generic) (.inl rfl) M (v.value i)
    have take := congrArg some (w.trans (decide_eq_false (by omega)))
    refine through (path:=.block 2 [.load (L.outAddrs 0)] (.branch false (.branch true
      (.block 5 [.store after] .stop)))) (d.code t) ?_
    exact path%[u.output,1,take,rfl,2,put,2,rfl,rfl,kept% 16]

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct dotArt v.value := by
  refine Invocation.certify (ntt:=false) dot_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Cycle.linear d rfl (valid v L) h.pos h.limit rfl (fun _ _ => rfl)
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.Dot
