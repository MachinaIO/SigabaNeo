import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformState

/-! # Secret coefficient scan in the decoded key generator -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Secret

open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

variable (q : Args) (i : ℕ)

private def kept : Bindings := q.secretSaved i

def top (j : ℕ) :=
  point 188 ((183,j)::(182,secretStart q.s i)::(175,cutoff (width q.s))::
    (171,q.key+q.s.keyStatus)::(15,q.coins)::(38,q.s.sampling.secretTrials)::(149,width q.s)::
    (172,q.s.sampling.radius)::kept q i)

private def hit (x : ℕ) :=
  point 202 ((188,x)::(149,width q.s)::kept q i)

private def miss :=
  point 198 ((171,q.key+q.s.keyStatus)::(172,q.s.sampling.radius)::kept q i)

private def posted :=
  point 199 ((172,q.s.sampling.radius)::kept q i)

def done (x : ℕ) :=
  point 211 ((172,x)::kept q i)

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M : Mem}
  (radius : q.s.sampling.radius < 2^16)
  {tape : WordTape} (code : (P.env t).code = uniform_kernel.body)
  (ok : Scan (P.env t) R M tape q.coins (secretStart q.s i) q.s.sampling.secretTrials (width q.s))

include code ok

private theorem step (j : ℕ) (hj : j < q.s.sampling.secretTrials) :
    Through P t R W M (top q i j) M
      (if (tape (secretStart q.s i+j)).val < cutoff (width q.s)
        then hit q i (tape (secretStart q.s i+j)).val else
        if j+1 < q.s.sampling.secretTrials then top q i (j+1) else miss q i) := by
  let v := (tape (secretStart q.s i+j)).val
  have test₁ := test_eq (tape (secretStart q.s i+j)).isLt (cutoff_lt ok.large ok.odd)
  by_cases found : v < cutoff (width q.s)
  · rw [ite_eq_left found]
    have g := test₁.trans (decide_eq_true found)
    refine through (path:=.block 7 [.load v] (.branch true .stop)) code ?_
    exact path%[4,ok.read j hj,2,congrArg some g,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · rw [ite_eq_right found]
    have g := test₁.trans (decide_eq_false found)
    have lim := ok.fits
    have lt : j+1 < 2^32 := by omega
    have inc := Nat.mod_eq_of_lt lt
    have test₂ := (congrArg (fun z => test 32 z q.s.sampling.secretTrials) inc).trans (test_eq lt lim)
    by_cases more : j+1 < q.s.sampling.secretTrials
    · rw [ite_eq_left more]
      have next := test₂.trans (decide_eq_true more)
      refine through (path:=.block 7 [.load v] (.branch false
        (.block 1 [] (.branch true .stop)))) code ?_
      exact path%[4,ok.read j hj,2,congrArg some g,1,congrArg some next,rfl,rfl,
        congrArg some inc,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,True.intro]
    · rw [ite_eq_right more]
      have next := test₂.trans (decide_eq_false more)
      refine through (path:=.block 7 [.load v] (.branch false
        (.block 1 [] (.branch false .stop)))) code ?_
      exact path%[4,ok.read j hj,2,congrArg some g,1,congrArg some next,rfl,rfl,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

include radius in
private theorem success (x : ℕ) (hx : x < 2^64) :
    Through P t R W M (hit q i x) M (done q i (x%(width q.s))) := by
  have hp : 0 < (width q.s) := Nat.zero_lt_of_lt ok.large
  have tst := highWord_test hx
  by_cases small : x < 2^32
  · have g := tst.trans (decide_eq_true small)
    have h : width q.s < 2^32 := by unfold width; omega
    refine through (path:=.block 2 [] (.branch true (.block 4 [] .stop))) code ?_
    exact path%[2,congrArg some g,2,exact_rem32 _ hp h,1,rfl,rfl,
      congrArg some (rem32_eq small h),rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  · have g := tst.trans (decide_eq_false small)
    refine through (path:=.block 2 [] (.branch false (.block 1 [] (.branch true .stop)))) code ?_
    exact path%[2,congrArg some g,exact_rem 64 _ hp ok.word,rfl,rfl,rfl,
      congrArg some (remU_eq hx ok.word),rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

omit ok in
private theorem failure
    (addr : (P.env t).bytes .generic 4 4 (q.key+q.s.keyStatus) = some q.status.locs)
    (lt : q.key+q.s.keyStatus < 2^64) :
    Atomic P t q.status R W M (miss q i) M (done q i q.s.sampling.radius) 1 := by
  have write : Atomic P t q.status R W M (miss q i) M (posted q i) 1 := by
    refine Atomic.issue (dest:=191) (ptr:=.disp 171 64 0) (src:=.imm 1)
      (by rw [code]; rfl) (congrArg some (disp_eq lt)) rfl (show 1 < 2^32 by decide) addr rfl ?_
    intro old
    exact path%[rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  refine write.step (through (path:=.branch true .stop) code ?_)
  exact path%[rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]

include radius in
theorem run
    (addr : (P.env t).bytes .generic 4 4 (q.key+q.s.keyStatus) = some q.status.locs)
    (lt : q.key+q.s.keyStatus < 2^64) :
    let r := secret q.s tape i
    Atomic P t q.status R W M (top q i 0) M (done q i (r.getD q.s.sampling.radius)) (flag r) :=
  scan ok (top q i) (hit q i) (done q i) (miss q i)
    (step q i code ok) (success q i radius code ok) (failure q i code addr lt)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Secret
