import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformState

/-! # Public coefficient scan in the decoded key generator -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Public

open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

variable (q : Args) (i : ℕ)

private def kept : Bindings := (60,q.publicIndex i)::q.saved i

def top (j : ℕ) :=
  point 84 ((89,j)::(62,q.publicStart i)::(88,cutoff q.m.p)::
    (84,q.key+q.s.keyStatus)::kept q i)

private def hit (x : ℕ) :=
  point 97 ((94,x)::kept q i)

private def miss :=
  point 94 ((84,q.key+q.s.keyStatus)::kept q i)

private def posted :=
  point 95 (kept q i)

def done (x : ℕ) :=
  point 107 ((98,x)::kept q i)

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M : Mem}
  {tape : WordTape} (code : (P.env t).code = uniform_kernel.body)
  (ok : Scan (P.env t) R M tape q.coins (q.publicStart i) q.s.sampling.publicTrials q.m.p)

include code ok

private theorem step (j : ℕ) (hj : j < q.s.sampling.publicTrials) :
    Through P t R W M (top q i j) M
      (if (tape (q.publicStart i+j)).val < cutoff q.m.p
        then hit q i (tape (q.publicStart i+j)).val else
        if j+1 < q.s.sampling.publicTrials then top q i (j+1) else miss q i) := by
  let v := (tape (q.publicStart i+j)).val
  have test₁ := test_eq (tape (q.publicStart i+j)).isLt (cutoff_lt ok.large ok.odd)
  by_cases found : v < cutoff q.m.p
  · rw [ite_eq_left found]
    have g := test₁.trans (decide_eq_true found)
    refine through (path:=.block 7 [.load v] (.branch true .stop)) code ?_
    exact path%[4,ok.read j hj,2,congrArg some g,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,True.intro]
  · rw [ite_eq_right found]
    have g := test₁.trans (decide_eq_false found)
    have lim := ok.fits
    have lt : j+1 < 2^32 := by omega
    have inc := Nat.mod_eq_of_lt lt
    have test₂ := (congrArg (fun z => test 32 z q.s.sampling.publicTrials) inc).trans (test_eq lt lim)
    by_cases more : j+1 < q.s.sampling.publicTrials
    · rw [ite_eq_left more]
      have next := test₂.trans (decide_eq_true more)
      refine through (path:=.block 7 [.load v] (.branch false
        (.block 1 [] (.branch true .stop)))) code ?_
      exact path%[4,ok.read j hj,2,congrArg some g,1,congrArg some next,rfl,rfl,
        congrArg some inc,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,True.intro]
    · rw [ite_eq_right more]
      have next := test₂.trans (decide_eq_false more)
      refine through (path:=.block 7 [.load v] (.branch false
        (.block 1 [] (.branch false .stop)))) code ?_
      exact path%[4,ok.read j hj,2,congrArg some g,1,congrArg some next,rfl,rfl,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,True.intro]

private theorem success (x : ℕ) (hx : x < 2^64) :
    Through P t R W M (hit q i x) M (done q i (x%q.m.p)) := by
  have hp : 0 < q.m.p := Nat.zero_lt_of_lt ok.large
  have tst := narrow_test hx ok.word
  by_cases small : x < 2^32 ∧ q.m.p < 2^32
  · have g := tst.trans (decide_eq_true small)
    have h := small.2
    refine through (path:=.block 3 [] (.branch true (.block 4 [] .stop))) code ?_
    exact path%[3,congrArg some g,2,exact_rem32 _ hp h,1,rfl,rfl,
      congrArg some (rem32_eq small.1 h),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,True.intro]
  · have g := tst.trans (decide_eq_false small)
    refine through (path:=.block 3 [] (.branch false (.block 1 [] (.branch true .stop)))) code ?_
    exact path%[3,congrArg some g,exact_rem 64 _ hp ok.word,rfl,rfl,rfl,
      congrArg some (remU_eq hx ok.word),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,True.intro]

omit ok in
private theorem failure
    (addr : (P.env t).bytes .generic 4 4 (q.key+q.s.keyStatus) = some q.status.locs)
    (lt : q.key+q.s.keyStatus < 2^64) :
    Atomic P t q.status R W M (miss q i) M (done q i 0) 1 := by
  have write : Atomic P t q.status R W M (miss q i) M (posted q i) 1 := by
    refine Atomic.issue (dest:=97) (ptr:=.disp 84 64 0) (src:=.imm 1)
      (by rw [code]; rfl) (congrArg some (disp_eq lt)) rfl (show 1 < 2^32 by decide) addr rfl ?_
    intro old
    exact path%[rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,True.intro]
  refine write.step (through (path:=.block 1 [] (.branch true .stop)) code ?_)
  exact path%[1,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,True.intro]

theorem run
    (addr : (P.env t).bytes .generic 4 4 (q.key+q.s.keyStatus) = some q.status.locs)
    (lt : q.key+q.s.keyStatus < 2^64) :
    let r := publicDraw q.s tape q.m q.tower i
    Atomic P t q.status R W M (top q i 0) M (done q i (r.getD 0)) (flag r) :=
  scan ok (top q i) (hit q i) (done q i) (miss q i)
    (step q i code ok) (success q i code ok) (failure q i code addr lt)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Public
