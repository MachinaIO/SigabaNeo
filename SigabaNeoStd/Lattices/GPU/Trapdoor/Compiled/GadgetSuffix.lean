import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFetch
import SigabaNeoStd.GPU.PTX.Block.Output

/-! # Additional words and the exact comparison inputs for a tied lane -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000


namespace Draw
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


def online (p : Plan) (k j : ℕ) := (p.addr.coins+(((j*p.s.n%2^64+p.start k)%2^64) <<< 3)%2^64)%2^64

theorem online_eq (f : Source p heap tape M) (hk : k < p.s.n) (lt : j < p.limit) :
    online p k j = p.addr.coins+8*p.localWord k j := by
  have l := f.regions.tape.lt f.placed (by decide) (f.valid.tape_lt hk lt)
  unfold Plan.localWord at l ⊢
  rw [online,Nat.mod_eq_of_lt (show j*p.s.n < 2^64 by omega),
    Nat.mod_eq_of_lt (show j*p.s.n+p.start k < 2^64 by omega),Nat.shiftLeft_eq,
    Nat.mul_comm _ (2^3),Nat.mod_eq_of_lt (show 2^3*(j*p.s.n+p.start k) < 2^64 by omega)]
  exact Nat.mod_eq_of_lt l

theorem stride_eq (f : Source p heap tape M) (hk : k < p.s.n) (lt : j+1 < p.limit) :
    (online p k j+8*p.s.n)%2^64 = online p k (j+1) := by
  have l := f.regions.tape.lt f.placed (by decide) (f.valid.tape_lt hk lt)
  rw [online_eq f hk (Nat.lt_of_succ_lt lt),online_eq f hk lt]
  unfold Plan.localWord at l ⊢
  rw [Nat.succ_mul j p.s.n] at l ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem left_lo (b : Stage p) :
    choose 1 (b.norm%2^64) (bit (decide (b.i < p.extras))) = Mac.chunk b.left 0 := by
  simp only [choose_eq,Stage.left,decide_eq_true_eq]
  split_ifs <;> unfold Mac.chunk <;> simp

theorem left_hi (h : b.Valid) :
    choose 0 (b.norm/2^64) (bit (decide (b.i < p.extras))) = Mac.chunk b.left 1 := by
  have := h.norm_range
  simp only [choose_eq,Stage.left,decide_eq_true_eq]
  split_ifs <;> unfold Mac.chunk <;> omega

def beyond (b : Stage p) :=
  AluOp.apply (.setp .gt 32 false) [b.i,AluOp.apply (.sub 32) [p.digits,p.length]]

theorem beyond_eq (h : b.Valid) : beyond b = bit (decide (p.extras < b.i)) := by
  have := h.plan.digits
  have := h.plan.count
  have := h.stage
  have sub : AluOp.apply (.sub 32) [p.digits,p.length] = p.extras := by
    rw [wrap_sub _ _ (by omega),Plan.extras]
    omega
  rw [beyond,sub]
  simp only [bit,AluOp.apply,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt (show b.i < 2^32 by omega),Nat.mod_eq_of_lt
      (show p.extras < 2^32 by unfold Plan.extras;omega),Int.ofNat_lt]

theorem right_lo (h : b.Valid) :
    choose (b.prev%2^64) 1 (beyond b) = Mac.chunk b.right 0 := by
  simp only [beyond_eq h,choose_eq,Stage.right,decide_eq_true_eq]
  split_ifs <;> unfold Mac.chunk <;> simp

theorem right_hi (h : b.Valid) :
    choose (b.prev/2^64) 0 (beyond b) = Mac.chunk b.right 1 := by
  have := h.prev_lt
  simp only [beyond_eq h,choose_eq,Stage.right,decide_eq_true_eq]
  split_ifs <;> unfold Mac.chunk <;> omega

theorem chunks (lx : x < 2^192) :
    x%2^128%2^64 = Mac.chunk x 0 ∧ x%2^128/2^64 = Mac.chunk x 1 ∧
    x/2^128 = Mac.chunk x 2 := by
  unfold Mac.chunk
  omega

def calling (a : Draw p) (pos i : ℕ) :=
  let c := a.test pos i
  point 867 ([(520,(a.offer pos i).value),(519,c.bucket),(518,c.high),
    (547,Mac.chunk c.distance 0),(551,Mac.chunk c.distance 1),(563,Mac.chunk c.distance 2),
    (733,Mac.chunk c.left 0),(731,Mac.chunk c.left 1),(730,Mac.chunk c.right 0),
    (728,Mac.chunk c.right 1),(734,2^c.logWidth),(739,a.suffix pos 0),
    (741,a.suffix pos 1),(743,a.suffix pos 2),(723,a.advance pos)] ++ a.carry pos i)

theorem Valid.inputs (h : a.Valid) (f : Source p heap a.tape M) (u : p.Id)
    (fit : a.used pos+3 ≤ p.limit) (i : ℕ) :
    Through (p.prog heap) u p.common blank M (a.resolving pos i) M (a.calling pos i) := by
  have args := Plan.arguments f.valid f.placed f.regions u
  have g := args.g.transport (S:=p.common) (fun _ => Or.inl) f.args
  have first := f.read u h.state.row (rfl : a.used pos = _) (by omega)
  have second := f.read u h.state.row (rfl : a.used pos+1 = _) (by omega)
  have third := f.read u h.state.row (rfl : a.used pos+2 = _) (by omega)
  change Load _ _ _ _ _ (disp (online p a.state.row (a.used pos+1))) _ at second
  change Load _ _ _ _ _ (disp (online p a.state.row (a.used pos+1+1))) _ at third
  have s1 := stride_eq (j:=a.used pos) f h.state.row (by omega)
  have s2 := stride_eq (j:=a.used pos+1) f h.state.row (by omega)
  rw [← s1] at second
  rw [← s2,← s1] at third
  obtain ⟨low,mid,top⟩ := chunks (a.distance_lt pos i)
  refine through (C:=gadget_kernel.body) (path:=.block 18 [
    .load p.s.g,.load (a.suffix pos 0),.load (a.suffix pos 1),.load (a.suffix pos 2)] .stop) rfl ?_
  exact path%[8,g,4,first,1,second,1,third,rfl,rfl,rfl,rfl,rfl,congrArg some low,
    congrArg some mid,congrArg some top,congrArg some (left_lo a.state),congrArg some (left_hi h.state),
    congrArg some (right_lo h.state),congrArg some (right_hi h.state),kept% 62]
end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
