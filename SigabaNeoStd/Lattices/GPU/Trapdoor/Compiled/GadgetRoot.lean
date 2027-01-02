import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRootRange
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStore

/-! # Range guards and publication of the root digit -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plan Octet

set_option maxRecDepth 65536
set_option maxHeartbeats 7900000

variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


namespace Plan

def fitsRoot (p : Plan) (x : ℕ) :=
  -(p.radius:ℤ) ≤ Lachesis.toInt 128 x ∧ Lachesis.toInt 128 x ≤ p.radius

instance (p : Plan) (x : ℕ) : Decidable (p.fitsRoot x) := by unfold fitsRoot;infer_instance

def rootStore (p : Plan) (k i x : ℕ) := point 3526
  ([(189,x%2^64),(52,0)] ++ p.outputRegs k i)

def highTest (r y : ℕ) := taken (TripleWord.flag (TripleWord.flags
  (bit (Cmp.gt.on 64 false (y%2^64) r)) (bit (Cmp.gt.on 64 true (y/2^64) 0))
  (TripleWord.same (y/2^64) 0)))

private theorem invert (w a b : ℕ) (s : Bool) :
    bit (Cmp.gt.on w s a b) = bit (Cmp.lt.on w s b a) := by
  simp only [Cmp.on,Cmp.test]

theorem highTest_eq (r : ℕ) (hx : x < 2^128) :
    highTest r x = Root.below (r,0) (DoubleWord.limbs x) := by
  have ht : x/2^64 < 2^64 := DoubleWord.hi_lt hx
  have e : TripleWord.same 0 (x/2^64) = TripleWord.same (x/2^64) 0 := by
    rw [TripleWord.same_eq (x:=0) (by decide) ht,
      TripleWord.same_eq ht (y:=0) (by decide)]
    apply congrArg bit
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq];exact eq_comm
  unfold highTest
  rw [← e,invert,invert]
  rfl

theorem rootGuard (f : Source p heap tape M) (u : p.Id) (k i : ℕ) (hx : x < 2^128) :
    Through (p.prog heap) u p.common blank M (p.rootPoint k i x) M
      (if p.fitsRoot x then p.rootStore k i x else p.returnPoint k i 0 1) := by
  have hc : Screen.At .gadget (p.prog heap) u := rfl
  have args := Plan.arguments f.valid f.placed f.regions u
  have param := args.g.transport (S:=p.common) (fun _ => Or.inl) f.args
  have lo := Root.under f.valid hx
  have hi := (highTest_eq (Root.radius p) hx).trans (Root.above f.valid hx)
  by_cases low : Lachesis.toInt 128 x < -(p.radius:ℤ)
  · have bad : ¬p.fitsRoot x := fun h => (not_lt.mpr h.1) low
    rw [ite_eq_right bad]
    rw [decide_eq_true low] at lo
    refine through (path:=.block 23 [.load p.s.g] (.branch true .stop)) hc ?_
    exact path%[1,param,21,congrArg some lo,rfl,rfl,kept% 10]
  rw [decide_eq_false low] at lo
  by_cases high : (p.radius:ℤ) < Lachesis.toInt 128 x
  · have bad : ¬p.fitsRoot x := fun h => (not_lt.mpr h.2) high
    rw [ite_eq_right bad]
    rw [decide_eq_true high] at hi
    refine through (path:=.block 23 [.load p.s.g] (.branch false
      (.block 8 [] (.branch true .stop)))) hc ?_
    exact path%[1,param,21,congrArg some lo,8,congrArg some hi,rfl,rfl,kept% 10]
  have good : p.fitsRoot x := ⟨not_lt.mp low,not_lt.mp high⟩
  rw [ite_eq_left good]
  rw [decide_eq_false high] at hi
  refine through (path:=.block 23 [.load p.s.g] (.branch false
    (.block 8 [] (.branch false .stop)))) hc ?_
  exact path%[1,param,21,congrArg some lo,8,congrArg some hi,rfl,rfl,kept% 10]

theorem writeRoot (f : Source p heap tape M) (u : p.Id) (hk : k < p.s.n) (x : ℕ) :
    Moves (p.prog heap) u blank (p.made k 0 u) M (p.put M k 0 (x%2^64))
      (p.rootStore k (lane u) x) (p.returnPoint k (lane u) 0 0) := by
  have hc : Screen.At .gadget (p.prog heap) u := rfl
  have br := Plan.nonlead k (lane_lt u)
  by_cases first : lane u = 0
  · have no := br.trans (decide_eq_false (not_not.mpr first))
    have write := Plan.write f u hk f.valid.digits.1 (rfl : p.dest k = _)
      (p.stored (Nat.mod_lt x (by decide)) M _ _)
    have owns (l : Loc) : p.column k 0 l ∨ blank l ↔ p.made k 0 u l :=
      ⟨fun o => ⟨first,o.elim id False.elim⟩,fun o => .inl o.2⟩
    refine moves (path:=.read (.block 4 [] (.branch false .stop))
      (.send (p.column k 0) false (.read (.branch true .stop) .stop))) hc owns ?_
    exact path%[4,congrArg some no,rfl,write,True.intro,rfl,rfl,rfl,kept% 10]
  · have yes := br.trans (decide_eq_true first)
    have skip (l : Loc) : blank l ↔ p.made k 0 u l :=
      ⟨False.elim,fun w => first w.1⟩
    refine moves (path:=.read (.block 4 [] (.branch true .stop)) .stop) hc skip ?_
    exact path%[4,congrArg some yes,rfl,rfl,kept% 10]

def publish (p : Plan) (x : ℕ) (v : ℕ → ℕ) :=
  if p.fitsRoot x then some (Function.update v 0 (x%2^64)) else none

theorem finalColumn (hk : k < p.s.n)
    {v : ℕ → ℕ} (data : ∀ j < p.digits, Stage.written p p.digits j →
      p.valueAt M k j (v j)) (x : ℕ) :
    p.blockAt (p.put M k 0 (x%2^64)) k (Function.update v 0 (x%2^64)) := by
  intro j hj
  by_cases first : j = 0
  · rw [first,Function.update_self]
    exact p.stored (Nat.mod_lt _ (by decide)) M _ _
  rw [Function.update_of_ne first]
  have w : Stage.written p p.digits j := by unfold Stage.written;split <;> omega
  exact Word.At.put_of (data j hj w) fun _ c m => first (adjacent hk hk c m).2

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
