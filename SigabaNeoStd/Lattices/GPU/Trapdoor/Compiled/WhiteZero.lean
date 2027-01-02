import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCells
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteStatus

/-! # The strided stores that clear an unfinished white row -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 4000000


variable {p : Plan} {heap : List Alloc} {M N : Mem} {x : State p.Id} {s z : Thread}
  {u : p.Id} {a : Round p} {i j k n : ℕ} {r : Round.Result} {tape : WordTape} {l : Loc}
  {R W : WriteSet}


namespace Clear

def dest (k i : ℕ) := Plan.cell (k*128+i)
def assigned (p : Plan) (k i : ℕ) := Stride.stripe (dest k) (p.need k) 32 i

def atEnd {p : Plan} (u : p.Id) := point 2661 [(0,u.2.val%64)]
def body (p : Plan) (k i : ℕ) (u : p.Id) :=
  point 2655 [(2381,i),(2405,p.draw+8*(k*128+i)),(42,p.need k),(0,u.2.val%64)]

theorem start_addr (f : Input p heap tape M) (hu : members k u) (lt : i < p.need k) :
    let r := AluOp.apply (.shr 64 false)
      [Linear.atWidth (Linear.dims p.s.coords) u.1 u.2 64,5]
    (((p.draw+(r <<< 10)%2^64)%2^64+wide i 8)%2^64) = p.draw+8*(k*128+i) := by
  have bound := f.regions.output.lt f.placed (by decide) (p.before lt).1
  have hi := (p.before lt).2
  dsimp only
  rw [Plan.warp_number f.valid hu,Nat.shiftLeft_eq,wide_eq (by omega) (by decide)]
  omega

theorem next_addr (f : Input p heap tape M) (lt : i+32 < p.need k) :
    (p.draw+8*(k*128+i)+256)%2^64 = p.draw+8*(k*128+(i+32)) := by
  have bound := f.regions.output.lt f.placed (by decide) (p.before lt).1
  omega

theorem stop_test (p : Plan) (k : ℕ) (hi : i < 128) :
    taken (ltU 32 ((i+32)%2^32) (p.need k)) = decide (i+32 < p.need k) := by
  have := p.need_lt k
  rw [Nat.mod_eq_of_lt (show i+32 < 2^32 by omega),lt_branch (by omega) (by omega)]

theorem one (f : Input p heap tape M) (u : p.Id) (lt : i < p.need k)
    (out : Word.At N 3 (8*(k*128+i)) 8 0) :
    Moves (p.prog heap) u p.common (dest k i) M N (body p k i u)
      (if i+32 < p.need k then body p k (i+32) u else atEnd u) := by
  have store := Plan.store f u (p.before lt).1 rfl out
  have hi := (p.before lt).2
  have g := stop_test p k hi
  have add : (i+32)%2^32 = i+32 := Nat.mod_eq_of_lt (by omega)
  have w (l : Loc) : dest k i l ∨ blank l ↔ dest k i l :=
    ⟨fun x => x.elim id False.elim,Or.inl⟩
  split
  · rename_i yes
    have test := g.trans (decide_eq_true yes)
    refine moves (C:=white_kernel.body)
      (path:=.read (.block 1 [] .stop) (.send (dest k i) false
        (.read (.block 3 [] (.branch true .stop)) .stop))) rfl w ?_
    exact path%[1,rfl,store,True.intro,3,congrArg some test,rfl,rfl,
      congrArg some add,congrArg some (next_addr f yes),kept% 2]
  · rename_i no
    have test := g.trans (decide_eq_false no)
    refine moves (C:=white_kernel.body)
      (path:=.read (.block 1 [] .stop) (.send (dest k i) false
        (.read (.block 3 [] (.branch false .stop)) .stop))) rfl w ?_
    exact path%[1,rfl,store,True.intro,3,congrArg some test,rfl,rfl,kept% 1]

theorem loop {i : ℕ} (f : Input p heap tape M) (u : p.Id) (out : p.Filled N k j Round.failed)
    (lower : j ≤ i) (lt : i < p.need k) :
    Moves (p.prog heap) u p.common (assigned p k i) M N (body p k i u) (atEnd u) := by
  have first := one f u lt (out i lower lt)
  unfold assigned
  rw [Stride.next lt]
  by_cases more : i+32 < p.need k
  · rw [ite_eq_left more] at first
    have rest := loop f u out (i:=i+32) (by omega) more
    exact first.chain rest (fun _ m => Plan.remaining_free (p:=p) (i:=j) ⟨i,lower,lt,m⟩)
  · rw [ite_eq_right more] at first
    rw [Stride.empty (not_lt.mp more)]
    exact first.cast (fun _ => ⟨Or.inl,fun x => x.elim id False.elim⟩)
termination_by p.need k-i

theorem owners (p : Plan) (k j : ℕ) (hk : k < 2*p.blocks) :
    Owners (members (n:=p.blocks) k) (p.remaining k j) (fun u => assigned p k (j+lane u)) := by
  constructor
  · intro l
    constructor
    · rintro ⟨i,lo,lt,c⟩
      obtain ⟨u,hu,e⟩ := obtain_lane hk (Nat.mod_lt (i-j) (by decide : 0 < 32))
      refine ⟨u,hu,(i-j)/32,by omega,?_⟩
      rw [show j+lane u+32*((i-j)/32) = i by omega]
      exact c
    · rintro ⟨u,_,n,lt,c⟩
      exact ⟨j+lane u+32*n,by omega,lt,c⟩
  · rintro t u ht hu l ⟨x,_,a⟩ ⟨y,_,b⟩
    have e := Plan.same a b
    have := lane_lt t
    have := lane_lt u
    exact unique (ht.trans hu.symm) (by omega)

end Clear


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
