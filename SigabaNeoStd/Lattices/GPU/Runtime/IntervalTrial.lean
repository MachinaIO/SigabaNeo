import SigabaNeoStd.Lattices.GPU.Runtime.IntervalArgs

namespace SigabaNeo.Lattices.GPU.Runtime.UniformInterval
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5800000

open Regs Reduction DoubleWord BitOps Sample Runtime.Uniform
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {j k : ℕ}

theorem step (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (r : Accesses P.init M R) (j : ℕ) (hj : j < v.trials) :
    Through P t R W M (v.trial L i j) M
      (if v.xs i j < B%v.span then v.trial L i (j+1) else v.stop L i (some (v.xs i j))) := by
  have load := readCoin d t r (x:=v.x) rfl hi hj
  have l := (Nat.mod_lt B h.span).trans_le h.spanMax
  have cmp := IntOp.lt_branch (coin_lt v.x v.trials i j) l
  obtain ⟨inc,more⟩ := Runtime.Uniform.more h.limitTrials hj
  rw [Input.trial,ite_eq_left hj]
  split
  · rename_i rejected
    have take := congrArg some (cmp.trans (decide_eq_true rejected))
    rw [Input.trial]
    split
    · rename_i yes
      have back := congrArg some (more.trans (decide_eq_true yes))
      refine through (path:=.block 6 [.load (v.xs i j)] (.branch true (.block 1 [] (.branch true
        .stop)))) (d.code t) ?_
      exact path%[3,load,2,take,1,back,rfl,rfl,congrArg some inc,kept% 20]
    · rename_i no
      have back := congrArg some (more.trans (decide_eq_false no))
      refine through (path:=.block 6 [.load (v.xs i j)] (.branch true (.block 1 [] (.branch false
        .stop)))) (d.code t) ?_
      exact path%[3,load,2,take,1,back,rfl,rfl,kept% 19]
  · rename_i accepted
    have take := congrArg some (cmp.trans (decide_eq_false accepted))
    refine through (path:=.block 6 [.load (v.xs i j)] (.branch false (.branch true
      .stop))) (d.code t) ?_
    exact path%[3,load,2,take,rfl,rfl,rfl,kept% 20]

theorem miss (d : Device v.call P L code) (i : ℕ) :
    Atomic P t target R W M (v.stop L i none) M (v.done L i 0) 1 := by
  obtain ⟨addr,ptr⟩ := Sample.address d t
  have write : Atomic P t target R W M (v.miss L i) M (point 150 (v.regs L i)) 1 := by
    refine Atomic.issue (w:=target) (dest:=131) (ptr:=.disp 8 64 0) (src:=.imm 1)
      (by rw [d.code];rfl) (congrArg some ptr) rfl (by decide) addr rfl ?_
    exact fun _ => kept% 19
  refine write.step ?_
  refine through (path:=.block 1 [] (.branch true .stop)) (d.code t) ?_
  exact path%[1,rfl,rfl,rfl,kept% 20]

theorem choose (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (r : Accesses P.init M R) :
    Atomic P t target R W M ((v.cycle L).body i) M (v.done L i (v.word i)) (v.bad i).toNat := by
  have start : Through P t R W M ((v.cycle L).body i) M (v.trial L i 0) := by
    rw [Input.trial,ite_eq_left h.trials]
    refine through (path:=.block 2 [] .stop) (d.code t) ?_
    exact path%[2,rfl,rfl,kept% 21]
  have endAt : v.trial L i v.trials = v.stop L i none := by
    rw [Input.trial,ite_eq_right (Nat.lt_irrefl _),Input.stop]
  have u : Through P t R W M (v.trial L i 0) M (v.stop L i (v.choice i)) :=
    scan v.span v.trials (v.xs i) _ _ endAt (step h d hi r)
  refine (start.chain u).before ?_
  unfold Input.word Input.bad
  cases e : v.choice i with
  | none => exact miss d i
  | some x =>
    have b := bounded (v.xs i) (coin_lt v.x v.trials i) (q:=v.span) (n:=v.trials) (i:=0) e
    change Atomic P t target R W M (v.stop L i (some x)) M
      (v.done L i ((v.first+x%v.span)%B)) 0
    refine Through.atomic (α:=ℕ) ?_
    refine through (path:=.block 7 [] .stop) (d.code t) ?_
    exact path%[7,rfl,rfl,congrArg some (shifted_eq h b),kept% 19]

end SigabaNeo.Lattices.GPU.Runtime.UniformInterval
