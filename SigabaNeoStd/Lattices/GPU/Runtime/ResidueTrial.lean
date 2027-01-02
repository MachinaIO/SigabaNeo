import SigabaNeoStd.Lattices.GPU.Runtime.ResidueArgs

namespace SigabaNeo.Lattices.GPU.Runtime.UniformResidue
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5600000

open Regs Reduction DoubleWord BitOps Sample Runtime.Uniform
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {j n : ℕ}

theorem step (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (j : ℕ) (hj : j < v.trials) :
    Through P t R W M (v.trial L i j) M
      (if v.xs i j < B%v.s.q i then v.trial L i (j+1) else v.stop L i (some (v.xs i j))) := by
  have load := readCoin d t r (x:=v.x) rfl hi hj
  have l := (Nat.mod_lt B (h.shape.q i).1).trans_le (h.shape.q i).2
  have cmp := IntOp.lt_branch (coin_lt v.x v.trials i j) l
  obtain ⟨inc,more⟩ := Runtime.Uniform.more h.limit hj
  rw [Input.trial,ite_eq_left hj]
  split
  · rename_i rejected
    have take := congrArg some (cmp.trans (decide_eq_true rejected))
    rw [Input.trial]
    split
    · rename_i yes
      have back := congrArg some (more.trans (decide_eq_true yes))
      rw [Input.active,Input.active]
      split
      ·
        refine through (path:=.block 7 [.load (v.xs i j)] (.branch true (.block 1 [] (.branch true
          .stop)))) (d.code t) ?_
        exact path%[4,load,2,take,1,back,rfl,rfl,congrArg some inc,kept% 16]
      ·
        refine through (path:=.block 7 [.load (v.xs i j)] (.branch true (.block 1 [] (.branch true
          .stop)))) (d.code t) ?_
        exact path%[4,load,2,take,1,back,rfl,rfl,congrArg some inc,kept% 16]
    · rename_i no
      have back := congrArg some (more.trans (decide_eq_false no))
      rw [Input.active,Input.miss]
      split
      ·
        refine through (path:=.block 7 [.load (v.xs i j)] (.branch true (.block 1 []
          (.branch false .stop)))) (d.code t) ?_
        exact path%[4,load,2,take,1,back,rfl,rfl,kept% 13]
      ·
        refine through (path:=.block 7 [.load (v.xs i j)] (.branch true (.block 1 []
          (.branch false .stop)))) (d.code t) ?_
        exact path%[4,load,2,take,1,back,rfl,rfl,kept% 13]
  · rename_i accepted
    have take := congrArg some (cmp.trans (decide_eq_false accepted))
    rw [Input.stop,Input.active]
    split
    ·
      refine through (path:=.block 7 [.load (v.xs i j)] (.branch false (.branch true
        .stop))) (d.code t) ?_
      exact path%[4,load,2,take,rfl,rfl,rfl,kept% 16]
    ·
      refine through (path:=.block 7 [.load (v.xs i j)] (.branch false (.branch true
        .stop))) (d.code t) ?_
      exact path%[4,load,2,take,rfl,rfl,rfl,kept% 16]

theorem hit (h : Valid v) (d : Device v.call P L code) (i : ℕ) (hx : x < B) :
    Through P t R W M (v.stop L i (some x)) M (v.done L i (x%v.s.q i)) := by
  have eq := congrArg some (norm_eq hx (h.shape.q i).1 (h.shape.q i).2)
  rw [Input.stop,Input.done]
  split
  ·
    refine through (path:=.block 6 [] .stop) (d.code t) ?_
    exact path%[6,rfl,rfl,eq,kept% 13]
  ·
    refine through (path:=.block 6 [] .stop) (d.code t) ?_
    exact path%[6,rfl,rfl,eq,kept% 13]

theorem miss (d : Device v.call P L code) (i : ℕ) :
    Atomic P t target R W M (v.stop L i none) M (v.done L i 0) 1 := by
  obtain ⟨addr,ptr⟩ := Sample.address d t
  rw [Input.stop,Input.miss,Input.done]
  split
  · have write : Atomic P t target R W M (point 78 (v.regs L i)) M (point 79 (v.regs L i)) 1 := by
      refine Atomic.issue (w:=target) (dest:=74) (ptr:=.disp 8 64 0) (src:=.imm 1)
        (by rw [d.code];rfl) (congrArg some ptr) rfl (by decide) addr rfl ?_
      exact fun _ => kept% 13
    refine write.step ?_
    refine through (path:=.block 1 [] (.branch true .stop)) (d.code t) ?_
    exact path%[1,rfl,rfl,rfl,kept% 14]
  · have write : Atomic P t target R W M (point 152 (v.regs L i)) M (point 153 (v.regs L i)) 1 := by
      refine Atomic.issue (w:=target) (dest:=130) (ptr:=.disp 8 64 0) (src:=.imm 1)
        (by rw [d.code];rfl) (congrArg some ptr) rfl (by decide) addr rfl ?_
      exact fun _ => kept% 13
    refine write.step ?_
    refine through (path:=.block 1 [] (.branch true .stop)) (d.code t) ?_
    exact path%[1,rfl,rfl,rfl,kept% 14]

theorem choose (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) :
    Atomic P t target R W M ((v.cycle L).body i) M (v.done L i (v.value i)) (v.bad i).toNat := by
  have endAt : v.trial L i v.trials = v.stop L i none := by
    rw [Input.trial,ite_eq_right (Nat.lt_irrefl _),Input.stop]
  have u : Through P t R W M (v.trial L i 0) M (v.stop L i (v.choice i)) :=
    scan (v.s.q i) v.trials (v.xs i) _ _ endAt (step h d hi r)
  refine ((beginDraw h d hi r).chain u).before ?_
  unfold Input.value Input.bad
  cases e : v.choice i with
  | none =>
    rw [Option.getD_none,Nat.zero_mod]
    exact miss d i
  | some x =>
    have b := bounded (v.xs i) (coin_lt v.x v.trials i) (q:=v.s.q i) (n:=v.trials) (i:=0) e
    exact (hit h d i b).atomic

end SigabaNeo.Lattices.GPU.Runtime.UniformResidue
