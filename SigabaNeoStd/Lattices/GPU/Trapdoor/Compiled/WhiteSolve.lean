import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteReserve

/-! # The comparison on disputed proposals -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 3000000


set_option exponentiation.threshold 1024
open Choice (FiniteLane)
variable {p : Plan} {heap : List Alloc} {M N : Mem} {s z : Thread}
  {u : p.Id} {a : Round p} {i : ℕ}

abbrev localFrame {p : Plan} (u : p.Id) := Resolve.scratch .white u
def inputLane {p : Plan} (u : p.Id) (l : Loc) := p.common l ∨ localFrame u l

namespace Round

def test (a : Round p) (i : ℕ) :=
  Resolve.white (a.distance i) p.exponent (a.offer i).b (a.offer i).top.val

theorem test_valid (h : p.s.Valid) (a : Round p) (i : ℕ) : (a.test i).Valid := by
  have db := a.distance_lt i
  have b : (a.offer i).b ≤ 16 := (Candidate.sample_bound ..).1
  have w := (p.sigma_eq ▸ p.sigma_lt h : 2^p.exponent < 2^64)
  exact ⟨db.trans (by decide : (2:ℕ)^64 < 2^192),
    (by decide : (1:ℕ) < 2^128),(by decide : (1:ℕ) < 2^128),w,
    b.trans (by decide : 16 ≤ 31),(a.offer i).top.isLt⟩

theorem ratio (a : Round p) (i : ℕ) :
    (a.test i).ratio = Fixed.quotient ((Argument.white (a.distance i) p.s.sigma).numerator % 2^384)
      (Argument.white (a.distance i) p.s.sigma).denominator := by
  have dist := a.distance_lt i
  have lt := Nat.mul_lt_mul_of_lt_of_lt dist dist
  have small : a.distance i*a.distance i < 2^384 := by omega
  have width : 2^(2*p.exponent) = p.s.sigma*p.s.sigma := by
    rw [p.sigma_eq,two_mul,pow_add]
  apply congrArg₂ Fixed.quotient
  · exact (Nat.mod_eq_of_lt small).symm
  · change 2^(2*p.exponent)*(1*1) = p.s.sigma*p.s.sigma
    rw [width,show (1:ℕ)*1=1 by rfl,mul_one]

theorem cutoff_eq (a : Round p) (i : ℕ) : (a.test i).threshold =
    Geometric.resolve (.white (a.distance i) p.s.sigma) (a.offer i).b :=
  congrArg (fun n => Fixed.cutoff n (a.offer i).b) (a.ratio i)

private theorem accept_eq {c : Resolve.Test} {x y z d q : ℕ}
    (h : c.draw x y z = d) (e : c.threshold = q) :
    c.accept x y z = decide (d < q) := by subst d; subst q; rfl

private theorem onTie {o : Option Bool} {b c : Bool} (pending : o.isNone = true)
    (r : b = c) : b = o.getD c := by
  cases o with
  | none => exact r
  | some _ => contradiction

theorem test_eq (pending : a.ties i = true) :
    (a.test i).accept (a.coin i 0) (a.coin i 1) (a.coin i 2) = a.accept i :=
  onTie (o:=a.quick i) (c:=a.exactTest i) pending
    (accept_eq (d:=Resolve.Coin.value (a.offer i).top.val (a.coin i 0) (a.coin i 1)
      (a.coin i 2)) rfl (a.cutoff_eq i))

theorem fast (h : a.ties (lane u) ≠ true) :
    Moves (p.prog heap) u p.common blank M N (a.spending u) (a.solved u) := by
  have pass : taken (AluOp.apply (.setp .ne 32 true) [Screen.code (a.quick (lane u)),2]) = true := by
    unfold ties at h
    rcases e : a.quick (lane u) with _|(_|_)
    · exact (h (by rw [e]; rfl)).elim
    · rfl
    · rfl
  have flag : choose 1 0 (AluOp.apply (.setp .eq 32 true) [Screen.code (a.quick (lane u)),1]) =
      (a.accept (lane u)).toNat := by
    unfold ties at h
    unfold accept
    rcases e : a.quick (lane u) with _|(_|_)
    · exact (h (by rw [e]; rfl)).elim
    · rfl
    · rfl
  refine moves (C:=white_kernel.body)
    (path:=.read (.block 3 [] (.branch true .stop)) .stop) rfl (fun _ => Iff.rfl) ?_
  exact path%[3,congrArg some pass,rfl,rfl,congrArg some flag,kept% 30]

theorem solution (f : Input p heap a.tape M) (v : a.Valid) (room : a.spent ≤ p.s.sampling.whiteTies)
    (u : p.Id) : ∃ N : Mem, ∀ s, Scalar.Live s (a.voted u) →
    FiniteLane (p.prog heap) u (inputLane u) M N s
      (fun z => Scalar.Live z (a.solved u)) (localFrame u) := by
  have pre := proceed (heap:=heap) (M:=M) (N:=M) f.valid v room u
  by_cases g : a.ties (lane u) = true
  · obtain ⟨N,run⟩ := Resolve.whiteCall (val:=(a.offer (lane u)).value)
      (Resolve.ready .white (p.call heap) u) (test_valid f.valid a (lane u)) (a.distance_lt _)
      (show a.coin (lane u) 0 < 2^64 from (a.tape _).isLt)
      (show a.coin (lane u) 1 < 2^64 from (a.tape _).isLt)
      (show a.coin (lane u) 2 < 2^64 from (a.tape _).isLt) M
    refine ⟨N,fun s hs => ?_⟩
    obtain ⟨x,l,hx⟩ := pre _ hs
    obtain ⟨y,r,hy,kept⟩ := triple f v room g (N:=M) _ hx
    refine .before ((l.before r).read fun _ => Or.inl)
      (((run y hy).read (S:=inputLane u) (fun _ => Or.inr)).map ?_)
    intro z hz
    have held : holds z (a.withFlag u) :=
      hx.save (kept.trans (hz.kept.smaller (by decide))) rfl (kept% 30)
    have eq : Scalar.Live z (Resolve.whiteValue (a.accept (lane u))) := by
      rw [← test_eq g]
      exact hz.value
    exact (Scalar.Live.refl eq.safe).cut eq.pc ⟨eq.reg _ _ rfl,held⟩
  · refine ⟨M,fun s hs => ?_⟩
    obtain ⟨x,l,hx⟩ := pre _ hs
    obtain ⟨y,r,hy⟩ := fast (heap:=heap) (M:=M) (N:=M) g _ hx
    exact (FiniteLane.plain ((l.before r).read (S:=inputLane u) (fun _ => Or.inl))
      (H:=fun z => Scalar.Live z (a.solved u)) hy).keep (fun _ e => e.elim)
        (fun _ => Or.inr) (fun _ _ _ => rfl)

end Round


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
