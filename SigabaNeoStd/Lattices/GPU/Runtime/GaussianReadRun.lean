import SigabaNeoStd.Lattices.GPU.Runtime.GaussianSites

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 10500000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

open IntOp
variable {s : Site}

/-- The compiler shares the logic but allocates four sets of temporaries.
None of the three cursor transitions changes the saved outer registers. -/
theorem readRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j : ℕ) (ok : c.Valid v.words)
    (boxOnly : s = none → n = v.bound+1) (b : 2 ≤ n) (l : n < B) :
    Through P t R W M (beforeRead v L i j s n c) M
      (tested v L i j s n (v.read i c (length (n-1)))) := by
  obtain ⟨pos,le⟩ := length_width b l
  let w := length (n-1)
  have cw : cvt w = w := cvt_eq (by unfold w;omega)
  have box : s = none → shr 18446744073709551615 (cvt (64-length v.bound)) = 2^w-1 := by
    intro y
    have u : w = length v.bound := by simp [w,boxOnly y]
    rw [← u,cvt_eq (by omega),shrMask le]
  have first : taken (eq32 (cvt w) 0) = false := by
    rw [cw,eq32_eq (by unfold w;omega) (by decide),taken_bit,decide_eq_false (by unfold w;omega)]
  have nonempty := congrArg some first
  have cmp : taken (ltU 32 c.avail (cvt w)) = decide (c.avail < w) := by
    rw [cw];exact short ok le
  have test := zero64 (left_lt h c)
  by_cases a : c.avail < w
  · have take := congrArg some (cmp.trans (decide_eq_true a))
    by_cases z : c.left v.words = 0
    · have last := congrArg some (test.trans (decide_eq_true z))
      rw [read_empty v i a z]
      cases s with
      | none =>
        refine through (path:=.block 1 [] (.branch true (.block 4 [] (.branch true
          .stop)))) (d.code t) ?_
        exact path%[1,take,4,last,rfl,rfl,rfl,rfl,congrArg some z.symm,kept% 33]
      | some phase =>
        cases phase with
        | geo k =>
          refine through (path:=.block 5 [] (.branch false (.block 1 [] (.branch true (.block 4 []
            (.branch true .stop)))))) (d.code t) ?_
          exact path%[5,nonempty,1,take,4,last,rfl,rfl,rfl,rfl,congrArg some z.symm,kept% 35]
        | whole k q a x neg =>
          refine through (path:=.block 5 [] (.branch false (.block 1 [] (.branch true (.block 4 []
            (.branch true .stop)))))) (d.code t) ?_
          exact path%[5,nonempty,1,take,4,last,rfl,rfl,rfl,rfl,congrArg some z.symm,kept% 43]
        | frac a x neg =>
          refine through (path:=.block 5 [] (.branch false (.block 1 [] (.branch true (.block 4 []
            (.branch true .stop)))))) (d.code t) ?_
          exact path%[5,nonempty,1,take,4,last,rfl,rfl,rfl,rfl,congrArg some z.symm,kept% 38]
    · have last := congrArg some (test.trans (decide_eq_false z))
      obtain ⟨load,result,address,left,avail,buf,success⟩ :=
        refill h d hi access ok le a z (t:=t)
      have avail : sub32 64 (sub32 (cvt w) c.avail) = (v.read i c w).cur.avail := by
        rw [cw];exact avail
      have buf : leftover (v.xs i c.used) (sub32 (cvt w) c.avail) = (v.read i c w).cur.buffer := by
        rw [cw];exact buf
      unfold tested
      rw [success]
      cases s with
      | none =>
        have value := congrArg some ((congrArg (mask _) (box rfl)).trans result)
        refine through (path:=.block 1 [] (.branch true (.block 4 [] (.branch false
          (.block 12 [.load (v.xs i c.used)] (.branch true (.block 6 [] .stop))))))) (d.code t) ?_
        exact path%[1,take,4,last,2,load,9,rfl,6,rfl,rfl,value,rfl,congrArg some left,
          congrArg some address,congrArg some avail,congrArg some buf,kept% 30]
      | some phase =>
        cases phase with
        | geo k =>
          refine through (path:=.block 5 [] (.branch false (.block 1 [] (.branch true (.block 4 []
            (.branch false (.block 12 [.load (v.xs i c.used)] (.branch true (.block 3 []
            .stop))))))))) (d.code t) ?_
          exact path%[5,nonempty,1,take,4,last,2,load,9,rfl,3,rfl,rfl,congrArg some result,rfl,
            congrArg some left,congrArg some address,congrArg some avail,congrArg some buf,kept% 32]
        | whole k q a x neg =>
          refine through (path:=.block 5 [] (.branch false (.block 1 [] (.branch true (.block 4 []
            (.branch false (.block 12 [.load (v.xs i c.used)] (.branch true (.block 3 []
            .stop))))))))) (d.code t) ?_
          exact path%[5,nonempty,1,take,4,last,2,load,9,rfl,3,rfl,rfl,congrArg some result,rfl,
            congrArg some left,congrArg some address,congrArg some avail,congrArg some buf,kept% 40]
        | frac a x neg =>
          refine through (path:=.block 5 [] (.branch false (.block 1 [] (.branch true (.block 4 []
            (.branch false (.block 12 [.load (v.xs i c.used)] (.branch true (.block 3 []
            .stop))))))))) (d.code t) ?_
          exact path%[5,nonempty,1,take,4,last,2,load,9,rfl,3,rfl,rfl,congrArg some result,rfl,
            congrArg some left,congrArg some address,congrArg some avail,congrArg some buf,kept% 35]
  · have take := congrArg some (cmp.trans (decide_eq_false a))
    obtain ⟨result,used,avail,buf,success⟩ := buffered v i ok le a
    have address : cursorAddr v L i c = cursorAddr v L i (v.read i c w).cur :=
      congrArg (atWord L.coinsAddr i v.words) used
    have left : c.left v.words = (v.read i c w).cur.left v.words :=
      congrArg (v.words - ·) used
    have avail : sub32 c.avail (cvt w) = (v.read i c w).cur.avail := by rw [cw];exact avail
    have buf : shr c.buffer (cvt w) = (v.read i c w).cur.buffer := by rw [cw];exact buf
    unfold tested
    rw [success]
    cases s with
    | none =>
      have value := congrArg some ((congrArg (mask _) (box rfl)).trans result)
      refine through (path:=.block 1 [] (.branch false (.branch true (.block 9 []
        .stop)))) (d.code t) ?_
      exact path%[1,take,rfl,9,rfl,rfl,value,rfl,congrArg some left,congrArg some address,
        congrArg some avail,congrArg some buf,kept% 30]
    | some phase =>
      cases phase with
      | geo k =>
        refine through (path:=.block 5 [] (.branch false (.block 1 [] (.branch false (.branch true
          (.block 6 [] .stop)))))) (d.code t) ?_
        exact path%[5,nonempty,1,take,rfl,6,rfl,rfl,congrArg some result,rfl,congrArg some left,
          congrArg some address,congrArg some avail,congrArg some buf,kept% 32]
      | whole k q a x neg =>
        refine through (path:=.block 5 [] (.branch false (.block 1 [] (.branch false (.branch true
          (.block 6 [] .stop)))))) (d.code t) ?_
        exact path%[5,nonempty,1,take,rfl,6,rfl,rfl,congrArg some result,rfl,congrArg some left,
          congrArg some address,congrArg some avail,congrArg some buf,kept% 40]
      | frac a x neg =>
        refine through (path:=.block 5 [] (.branch false (.block 1 [] (.branch false (.branch true
          (.block 6 [] .stop)))))) (d.code t) ?_
        exact path%[5,nonempty,1,take,rfl,6,rfl,rfl,congrArg some result,rfl,congrArg some left,
          congrArg some address,congrArg some avail,congrArg some buf,kept% 35]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
