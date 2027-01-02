import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteOffer
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveCall

/-! # Allocating three-word suffixes in ballot order -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 3000000


set_option exponentiation.threshold 1024

variable {p : Plan} {heap : List Alloc} {M N : Mem} {s z : Thread}
  {u : p.Id} {a : Round p} {i : ℕ}

def pop (f : ℕ → Bool) (i : ℕ) :=
  AluOp.apply (.popc 32) [AluOp.apply (.and 32) [mask f,2^i-1]]

theorem pop_eq (f : ℕ → Bool) (hi : i ≤ 32) : pop f i = rank f i := by
  have bound : mask f &&& (2^i-1) < 2^32 := lt_of_le_of_lt Nat.and_le_left (mask_lt f)
  unfold pop
  change AluOp.apply (.popc 32) [(mask f &&& (2^i-1))%2^32] = _
  rw [Nat.mod_eq_of_lt bound]
  exact Ballot.rank_eq f hi

def clearStart (p : Plan) (k made : ℕ) (u : p.Id) :=
  point 2627 ((47,made)::(42,p.need k)::(10,p.draw)::Plan.hardware u)

namespace Round

def spending (a : Round p) (u : p.Id) :=
  point 211 ((200,a.spent)::(197,mask a.ties)::(a.candidate u ++ a.regs u))

def withFlag (a : Round p) (u : p.Id) : Bindings :=
  (200,a.spent)::(87,(a.offer (lane u)).value)::a.regs u

def solved (a : Round p) (u : p.Id) :=
  point 2604 ((204,(a.accept (lane u)).toNat)::a.withFlag u)

def rawSpent (a : Round p) :=
  (a.used+extend (AluOp.apply (.popc 32) [mask a.ties]))%2^64

theorem spend_eq (h : p.s.Valid) (v : a.Valid) : a.rawSpent = a.spent := by
  have hi := rank_le a.ties 32
  change (a.used+extend (AluOp.apply (.popc 32) [mask a.ties]))%2^64 = _
  rw [show AluOp.apply (.popc 32) [mask a.ties] = rank a.ties 32 from total _,
    extend_eq (by omega)]
  exact Nat.mod_eq_of_lt (v.spent h)

theorem spending_test (h : p.s.Valid) (v : a.Valid) :
    taken (AluOp.apply (.setp .gt 64 false) [a.rawSpent,p.s.sampling.whiteTies]) =
      decide (p.s.sampling.whiteTies < a.spent) := by
  have hi : p.s.sampling.whiteTies < 2^64 := by have := p.ties h; omega
  rw [spend_eq h v]
  simp only [AluOp.apply,IntOp.taken,Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (v.spent h),Int.ofNat_lt]
  split <;> rename_i e <;> simp [e]

theorem overflow (h : p.s.Valid) (v : a.Valid) (bad : p.s.sampling.whiteTies < a.spent)
    (u : p.Id) : Moves (p.prog heap) u p.common blank M N (a.voted u)
      (clearStart p a.row a.made u) := by
  have g := (spending_test h v).trans (decide_eq_true bad)
  refine moves (C:=white_kernel.body)
    (path:=.read (.block 4 [] (.branch true .stop)) .stop) rfl (fun _ => Iff.rfl) ?_
  exact path%[4,congrArg some g,rfl,rfl,kept% 10]

theorem proceed (h : p.s.Valid) (v : a.Valid) (room : a.spent ≤ p.s.sampling.whiteTies)
    (u : p.Id) : Moves (p.prog heap) u p.common blank M N (a.voted u) (a.spending u) := by
  have g := (spending_test h v).trans (decide_eq_false (not_lt.mpr room))
  refine moves (C:=white_kernel.body)
    (path:=.read (.block 4 [] (.branch false .stop)) .stop) rfl (fun _ => Iff.rfl) ?_
  exact path%[4,congrArg some g,rfl,rfl,congrArg some (spend_eq h v),kept% 33]

def rawSuffix (a : Round p) (i : ℕ) :=
  (((((a.used+extend (pop a.ties i))%2^64*3)%2^64+p.start a.row)%2^64+p.reserve)%2^64)

theorem suffix_eq (h : p.s.Valid) (v : a.Valid) (hi : i < 32) :
    a.rawSuffix i = a.suffix i := by
  have := rank_le a.ties i
  have := v.used
  have := p.ties h
  have := p.reserve_lt h
  have := Plan.start_lt h v.active
  rw [rawSuffix,pop_eq _ hi.le,extend_eq (by omega)]
  unfold suffix
  omega

def rawCall (a : Round p) (i : ℕ) :=
  Resolve.whiteSource (a.distance i) p.exponent (a.offer i).b (a.offer i).top.val
    (a.offer i).value (a.coin i 0) (a.coin i 1) (a.coin i 2)

theorem triple (f : Input p heap a.tape M) (v : a.Valid) (room : a.spent ≤ p.s.sampling.whiteTies)
    (pending : a.ties (lane u) = true) :
    Preserves (p.prog heap) u 202 p.common blank M N (a.spending u) (a.rawCall (lane u)) := by
  have hi := lane_lt u
  have g : taken (AluOp.apply (.setp .ne 32 true) [Screen.code (a.quick (lane u)),2]) = false := by
    have eq : a.quick (lane u) = none := Option.isNone_iff_eq_none.mp pending
    rw [eq]; rfl
  have lt := v.suffix hi pending room
  have addr := suffix_eq f.valid v hi
  have x := f.read u 0 addr (by omega)
  have y := f.read u 1 addr (by omega)
  have z := f.read u 2 addr (by omega)
  refine protectedPath (C:=white_kernel.body)
    (path:=.read (.block 3 [] (.branch false (.block 14 [.load (a.coin (lane u) 0),
      .load (a.coin (lane u) 1),.load (a.coin (lane u) 2)] .stop))) .stop)
    rfl (fun _ => Iff.rfl) ?_
  intro saved
  exact path%[rfl,3,congrArg some g,rfl,11,x,y,z,rfl,rfl,rfl,rfl,rfl,
    congrArg some (Candidate.abs_eq (a.value_lt _)),rfl,congrArg some p.sigma_eq,kept% 3]

end Round


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
