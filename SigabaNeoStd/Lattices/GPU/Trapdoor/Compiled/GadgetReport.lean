import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStart
import SigabaNeoStd.GPU.PTX.Block.AfterMax

/-! # Selecting the status and the lane that publishes each coefficient -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 46000
set_option maxHeartbeats 7200000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

def done := point 199 []
def accumulated (p : Plan) (k : ℕ) (pc : ℕ) := point pc ((80,p.digits)::p.outputRegs k 0)
def publishAt (p : Plan) (k bad : ℕ) := point 78 ((52,bad)::(80,p.digits)::p.outputRegs k 0)
def message (p : Plan) (k code : ℕ) := point 102
  ((84,code)::(82,p.s.dim)::(83,p.s.n)::(80,p.digits)::p.outputRegs k 0)
def atom (p : Plan) (k code : ℕ) := point 107
  ((84,code)::(108,p.addr.out+p.s.outStatus)::(80,p.digits)::p.outputRegs k 0)
def error (p : Plan) (x flag : ℕ) := if p.prime ≤ x then 2 else if flag = 0 then 1 else flag

theorem error_lt (p : Plan) (x : ℕ) (hy : y < 2^32) : p.error x y < 2^32 := by
  unfold error
  split_ifs <;> omega

theorem exit (hs : Live s done) :
    ∃ z, Lane (p.prog heap) u blank M N s z blank ∧ Maximum.halt (p.prog heap) u z := by
  have pc : s.pc = 199 := hs.pc
  exact ⟨_,Lane.exit hs.safe (by rw [pc];rfl),rfl,hs.safe⟩

theorem leave (hc : Screen.At .gadget (p.prog heap) u) (hi : i < 8) (ne : i ≠ 0) :
    Through (p.prog heap) u blank blank M (p.returnPoint k i x y) M done := by
  have go := (nonlead k hi).trans (decide_eq_true ne)
  refine through (path:=.block 3 [] (.branch true .stop)) hc ?_
  exact path%[3,congrArg some go,rfl,rfl,True.intro]

private theorem vectorIn {e : Env Reg Loc} {w a : ℕ} {vs : List ℕ}
    (h : VectorAt e Word.Param M (.sp .param) w a vs)
    (allow : ∀ l, Word.Param l → R l) (same : ∀ l, Word.Param l → M l = N l) :
    VectorAt e R N (.sp .param) w a vs := by
  obtain ⟨us,eq,ls,loc,read⟩ := h
  refine ⟨_,eq,_,loc,?_⟩
  clear eq loc
  induction read with
  | nil => exact .nil
  | cons size perm lt mem _ ih =>
    refine .cons size (fun l hl => allow _ (perm _ hl)) lt (fun j l hj => ?_) ih
    rw [← same l (perm l (List.mem_of_getElem? hj)),mem j l hj]

theorem okCase (f : Source p heap tape M) (u : p.Id) (k : ℕ) :
    Through (p.prog heap) u p.common blank M (p.success k 0) M (p.accumulated k 119) := by
  have args := arguments f.valid f.placed f.regions u
  have allow : ∀ l, Word.Param l → p.common l := fun _ => Or.inl
  have first := (nonlead k (by decide : 0 < 8)).trans (show decide ((0:ℕ) ≠ 0) = false by decide)
  refine through (C:=gadget_kernel.body)
    (path:=.block 3 [] (.branch false
        (.block 2 [.load p.s.digits] (.branch true .stop)))) rfl ?_
  exact path%[3,congrArg some first,args.digits.transport allow f.args,1,rfl,rfl,rfl,kept% 9]

theorem errorCase (f : Source p heap tape M) (u : p.Id) (k x : ℕ) :
    Through (p.prog heap) u p.common blank M (p.returnPoint k 0 x 1) M (p.publishAt k x) := by
  have args := arguments f.valid f.placed f.regions u
  have allow : ∀ l, Word.Param l → p.common l := fun _ => Or.inl
  have first := (nonlead k (by decide : 0 < 8)).trans (show decide ((0:ℕ) ≠ 0) = false by decide)
  refine through (C:=gadget_kernel.body)
    (path:=.block 3 [] (.branch false
        (.block 2 [.load p.s.digits] (.branch false .stop)))) rfl ?_
  exact path%[3,congrArg some first,args.digits.transport allow f.args,1,rfl,rfl,rfl,kept% 10]

theorem chooseMessage (f : Source p heap tape M) (u : p.Id) (k x : ℕ) {flag : ℕ}
    (flagAt : Word.At M 3 p.s.drawStatus 4 flag) :
    Through (p.prog heap) u p.common blank M (p.publishAt k (bit (decide (p.prime ≤ x)))) M
      (p.message k (p.error x flag)) := by
  have args := arguments f.valid f.placed f.regions u
  have allow : ∀ l, Word.Param l → p.common l := fun _ => Or.inl
  unfold error
  by_cases bad : p.prime ≤ x
  · rw [decide_eq_true bad,ite_eq_left bad]
    refine through (C:=gadget_kernel.body)
      (path:=.block 3 [.load p.s.dim,
            .load p.s.n] (.branch true .stop)) rfl ?_
    exact path%[args.dim.transport allow f.args,args.n.transport allow f.args,1,rfl,rfl,rfl,kept% 12]
  rw [decide_eq_false bad,ite_eq_right bad]
  by_cases zero : flag = 0
  · subst flag
    rw [ite_eq_left rfl]
    refine through (C:=gadget_kernel.body)
      (path:=.block 3 [.load p.s.dim,
            .load p.s.n] (.branch false
          (.block 18 [.load p.addr.draw,.vector [p.s.width,p.s.dim],.vector [p.s.count,p.s.digits],
            .load 0] (.branch true .stop)))) rfl ?_
    exact path%[args.dim.transport allow f.args,args.n.transport allow f.args,1,rfl,args.draw.transport allow f.args,
      rfl,vectorIn args.dimensions allow f.args,2,rfl,vectorIn args.shape allow f.args,11,loadFlag f u flagAt,1,
      rfl,rfl,rfl,kept% 12]
  rw [ite_eq_right zero]
  have no := (isZero32_eq flagAt.1).trans (decide_eq_false zero)
  refine through (C:=gadget_kernel.body)
    (path:=.block 3 [.load p.s.dim,
          .load p.s.n] (.branch false
        (.block 18 [.load p.addr.draw,.vector [p.s.width,p.s.dim],.vector [p.s.count,p.s.digits],
          .load flag] (.branch false
        (.block 1 [] .stop))))) rfl ?_
  exact path%[args.dim.transport allow f.args,args.n.transport allow f.args,1,rfl,args.draw.transport allow f.args,
    rfl,vectorIn args.dimensions allow f.args,2,rfl,vectorIn args.shape allow f.args,11,loadFlag f u flagAt,1,
    congrArg some no,1,rfl,rfl,kept% 12]

theorem findStatus (f : Source p heap tape M) (u : p.Id) (k x : ℕ) :
    Through (p.prog heap) u p.common blank M (p.message k x) M (p.atom k x) := by
  have args := arguments f.valid f.placed f.regions u
  have allow : ∀ l, Word.Param l → p.common l := fun _ => Or.inl
  have addr : (((((extend p.s.dim*p.s.n)%2^64) <<< 3)%2^64+p.addr.out)%2^64) =
      p.addr.out+p.s.outStatus := by
    have lt := f.regions.status.end_le f.placed
    unfold outStatus coords at lt ⊢
    rw [extend_eq f.valid.shape.dim,Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  refine through (C:=gadget_kernel.body)
    (path:=.block 5 [.load p.addr.out] .stop) rfl ?_
  exact path%[args.out.transport allow f.args,4,rfl,rfl,rfl,congrArg some addr,kept% 9]

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
