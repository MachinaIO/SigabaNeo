import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileRoots
import SigabaNeoStd.GPU.PTX.Block.Quotient

/-! # Both integer division paths in the matrix source view -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


theorem narrowQuot {x : ℕ} (h : x < 2^32) :
    extend (quot 32 (narrow x) (narrow 1)) = x := by
  rw [narrow_eq h,narrow_eq (by decide),quot_eq h (by decide),Nat.div_one,extend_eq h]

theorem wideQuot {x : ℕ} (h : x < 2^64) : quot 64 x 1 = x := by
  rw [quot_eq h (by decide),Nat.div_one]

theorem column {x q : ℕ} (h : x < 2^64) (e : q = x) :
    AluOp.apply (.sub 64) [x,(q*1)%2^64] = 0 := by
  rw [e,Nat.mul_one,Nat.mod_eq_of_lt h,wrap_sub _ _ (by omega)]
  omega

theorem firstIndex (h : b.Tiled κ) (a : b.Lane) : extend ((a.val+0)%2^32) = a.val := by
  have := h.sizeOf
  rw [extend_eq (by omega),Nat.mod_eq_of_lt (by omega),Nat.add_zero]

namespace F
def opened (b : Plan) (d : Job) (t : b.Tiles) : Bindings :=
  (64,b.m)::(68,b.number t.1)::(73,0)::(75,t.2)::initialRegs b d t

def reading (b : Plan) (d : Job) (t : b.Tiles) := point 81 (opened b d t)

theorem locateRow (u : Ready false b d heap t.1) :
    let P := b.fast false heap
    Through P t (d.read b) blank P.init (tableDone b d t) P.init (reading b d t) := by
  have lim := (u.h.number_lt t.1).trans u.h.polys
  have ix := firstIndex u.h t.2
  by_cases h : b.number t.1 < 2^32
  · have test := (narrow_test lim (by decide : 1 < 2^64)).trans (decide_eq_true ⟨h,by decide⟩)
    refine through (C:=ntt_forward_kernel.body)
      (path:=.block 4 [] (.branch true (.block 8 [] .stop))) rfl ?_
    exact path%[4,congrArg some test,8,rfl,rfl,rfl,congrArg some (narrowQuot h),congrArg some (column lim (narrowQuot h)),
      congrArg some ix,kept% 14]
  · have test := (narrow_test lim (by decide : 1 < 2^64)).trans
      (decide_eq_false (fun a => h a.1))
    refine through (C:=ntt_forward_kernel.body)
      (path:=.block 4 [] (.branch false (.block 1 [] (.branch true (.block 4 [] .stop))))) rfl ?_
    exact path%[4,congrArg some test,1,rfl,4,rfl,rfl,rfl,congrArg some (wideQuot lim),congrArg some (column lim (wideQuot lim)),
      congrArg some ix,kept% 14]

end F

namespace I
def opened (b : Plan) (d : Job) (t : b.Tiles) : Bindings :=
  (65,b.m)::(69,b.number t.1)::(74,0)::(76,t.2)::initialRegs b d t

def reading (b : Plan) (d : Job) (t : b.Tiles) := point 82 (opened b d t)

theorem locateRow (u : Ready true b d heap t.1) :
    let P := b.fast true heap
    Through P t (d.read b) blank P.init (tableDone b d t) P.init (reading b d t) := by
  have lim := (u.h.number_lt t.1).trans u.h.polys
  have ix := firstIndex u.h t.2
  by_cases h : b.number t.1 < 2^32
  · have test := (narrow_test lim (by decide : 1 < 2^64)).trans (decide_eq_true ⟨h,by decide⟩)
    refine through (C:=ntt_inverse_kernel.body)
      (path:=.block 4 [] (.branch true (.block 8 [] .stop))) rfl ?_
    exact path%[4,congrArg some test,8,rfl,rfl,rfl,congrArg some (narrowQuot h),congrArg some (column lim (narrowQuot h)),
      congrArg some ix,kept% 15]
  · have test := (narrow_test lim (by decide : 1 < 2^64)).trans
      (decide_eq_false (fun a => h a.1))
    refine through (C:=ntt_inverse_kernel.body)
      (path:=.block 4 [] (.branch false (.block 1 [] (.branch true (.block 4 [] .stop))))) rfl ?_
    exact path%[4,congrArg some test,1,rfl,4,rfl,rfl,rfl,congrArg some (wideQuot lim),congrArg some (column lim (wideQuot lim)),
      congrArg some ix,kept% 15]

end I

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
