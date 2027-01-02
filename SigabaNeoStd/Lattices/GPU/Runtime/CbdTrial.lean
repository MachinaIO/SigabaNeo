import SigabaNeoStd.Lattices.GPU.Runtime.CbdLoop

namespace SigabaNeo.Lattices.GPU.Runtime.Cbd
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7200000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {j k n : ℕ} {c : Cursor}

def Input.done (v : Input) (L : PtxHeapLayout 0 1) (i x : ℕ) :=
  point 256 ([(81,L.outAddrs 0),(60,x)] ++ v.regs L i)

theorem choose (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (r : Accesses P.init M R) :
    Through P t R W M ((v.cycle L).body i) M (v.done L i (v.word i)) := by
  have u := source (d.io t) r
  have nz := congrArg some ((zero64 (h.limitEta.trans (by decide : 2^63 < B))).trans
    (decide_eq_false h.eta.ne'))
  have first : Through P t R W M ((v.cycle L).body i) M (running v L i false 0) := by
    rw [running,ite_eq_left h.rounds]
    refine through (path:=.block 9 [] (.branch false (.block 5 [] .stop))) (d.code t) ?_
    exact path%[9,nz,5,rfl,rfl,rfl,rfl,congrArg some (initialPtr v L i),kept% 18]
  have mid : Through P t R W M (running v L i false v.rounds) M (running v L i true 0) := by
    simp only [running,Nat.lt_irrefl,ite_false,h.rounds,ite_true]
    refine through (path:=.branch false (.block 2 [] .stop)) (d.code t) ?_
    exact path%[nz,2,rfl,rfl,kept% 21]
  refine (first.chain (run h d hi r false)).chain
    (mid.chain ((run h d hi r true).chain ?_))
  rw [running,ite_eq_right (Nat.lt_irrefl _)]
  refine through (path:=.block 2 [.load (L.outAddrs 0)] .stop) (d.code t) ?_
  exact path%[u.output,1,rfl,rfl,rfl,congrArg some (diff h i),kept% 14]

end SigabaNeo.Lattices.GPU.Runtime.Cbd
