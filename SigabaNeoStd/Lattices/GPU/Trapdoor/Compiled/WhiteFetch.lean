import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEnter
import SigabaNeoStd.GPU.PTX.Block.Retain

/-! # Reading one or two proposal words per lane -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64

set_option maxRecDepth 24576
set_option maxHeartbeats 3700000


structure Input (p : Plan) (heap : List Alloc) (tape : WordTape) (M : Mem) : Prop where
  valid : p.s.Valid
  placed : Placed heap
  regions : p.Regions heap
  adm : (p.call heap).Admits white_kernel
  args : ∀ l, Word.Param l → (p.prog heap).init l = M l
  words : ArrayAt M 4 0 8 p.s.perturbWords (fun j => (tape j).val)

variable {p : Plan} {heap : List Alloc} {tape : WordTape} {M N : Mem}
  {u : p.Id} {a : Round p} {i : ℕ}

def address (base i j : ℕ) :=
  ofInt 64 (((base+(i <<< 3)%2^64)%2^64:ℕ)+(↑(8*j:ℕ):ℤ))

theorem Input.read (f : Input p heap tape M) (u : p.Id) (j : ℕ)
    {n : ℕ} (e : n = i) (lt : i+j < p.s.whiteWords) :
    Load ((p.prog heap).env u) p.common M (.sp .global) 8 (address p.coins n j)
      (tape (i+j)).val := by
  have hi : i+j < p.s.perturbWords := by unfold perturbWords; omega
  have l := f.regions.tape.lt f.placed (by decide) hi
  have eq : address p.coins n j = p.coins+8*(i+j) := by
    rw [e,address,Nat.shiftLeft_eq,show i*2^3 = 8*i by omega,
      Nat.mod_eq_of_lt (show 8*i < 2^64 by omega),
      Nat.mod_eq_of_lt (show p.coins+8*i < 2^64 by omega),← Int.natCast_add,asNat]
    omega
  rw [eq]
  exact f.regions.load f.adm u (fun _ => id) f.words lt

namespace Round

def fetched (a : Round p) (u : p.Id) :=
  point 77 ((77,a.word (lane u))::(79,a.extra (lane u))::a.regs u)

theorem valid_addr (h : p.s.Valid) (v : a.Valid) (hi : i < 32) :
    (p.start a.row+i+((extend a.index*p.s.proposalWords%2^64) <<< 5)%2^64)%2^64 = a.pos i := by
  rw [p.shifted _ (v.index.trans (p.rounds h))]
  have hw := (v.word hi).1.trans (p.tape_lt h)
  exact Nat.mod_eq_of_lt (show a.pos i < 2^64 by omega)

theorem fetch (f : Input p heap a.tape M) (v : a.Valid) (u : p.Id) :
    Moves (p.prog heap) u p.common blank M N (a.top u) (a.fetched u) := by
  have hi := lane_lt u
  have e := valid_addr f.valid v hi
  have first := f.read u 0 e (v.word hi).1
  rcases p.pace with small|large
  · have test : taken (AluOp.apply (.setp .ne 32 true) [p.s.proposalWords,2]) = true :=
      by rw [small]; rfl
    have empty : a.extra (lane u) = 0 := by simp [extra,small]
    refine moves (C:=white_kernel.body)
      (path:=.read (.block 9 [.load (a.word (lane u))] (.branch true .stop)) .stop)
      rfl (fun _ => Iff.rfl) ?_
    exact path%[6,first,2,congrArg some test,rfl,rfl,rfl,congrArg some empty.symm,kept% 28]
  · have test : taken (AluOp.apply (.setp .ne 32 true) [p.s.proposalWords,2]) = false :=
      by rw [large]; rfl
    have second := f.read u 32 e ((v.word hi).2 large)
    have got : a.extra (lane u) = (a.tape (a.pos (lane u)+32)).val := by simp [extra,large]
    refine moves (C:=white_kernel.body)
      (path:=.read (.block 9 [.load (a.word (lane u))] (.branch false
        (.block 1 [.load (a.tape (a.pos (lane u)+32)).val] .stop))) .stop)
      rfl (fun _ => Iff.rfl) ?_
    exact path%[6,first,2,congrArg some test,second,rfl,rfl,rfl,congrArg some got.symm,kept% 28]

end Round


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
