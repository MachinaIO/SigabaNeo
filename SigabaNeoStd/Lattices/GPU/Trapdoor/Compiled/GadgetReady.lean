import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLoop

/-! # Initializing the rejection loop with directed reciprocal bounds -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plan Octet

set_option maxRecDepth 65536
set_option maxHeartbeats 6200000


namespace Draw
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


def initialized (a : Draw p) (pos i : ℕ) :=
  point 544 ([(273,p.extras),(272,pos),(334,0)] ++ a.roundedRegs i)

def fractions (a : Draw p) (pos i : ℕ) :=
  let x := a.state.left
  let y := a.state.right
  point 558 ([(469,x/2^64),(470,x%2^64),(471,y/2^64),(472,y%2^64),
    (272,pos)] ++ a.controls i)

def stride (a : Draw p) := extend (choose 2 1 (Candidate.flag a.state.half))

theorem Valid.stride_eq (h : a.Valid) : a.stride = a.pace := by
  rw [stride,Candidate.flag_eq h.state.half_lt,choose_eq,pace,Stage.step,stepWords]
  simp only [decide_eq_true_eq,gt_iff_lt]
  split <;> rfl

theorem Valid.small (h : a.Valid) : ltU 32 a.state.i p.extras =
    bit (decide (a.state.i < p.extras)) := by
  have := h.state.stage
  have := h.state.plan.digits
  exact ltU_eq (by omega) (by unfold Plan.extras;omega)

private theorem lowChunk (x : ℕ) : Mac.chunk x 0 = x%2^64 := by unfold Mac.chunk; simp
private theorem highChunk (hx : x < 2^128) : Mac.chunk x 1 = x/2^64 := by unfold Mac.chunk;omega

theorem Valid.fractions (h : a.Valid) (hc : Screen.At .gadget (p.prog heap) u)
    (pos i : ℕ) :
    Moves (p.prog heap) u blank blank M M (a.fractions pos i) (a.start pos i) := by
  intro s hs
  obtain ⟨v,path,live,kept⟩ := Screen.divide (M:=M) (N:=M) hc h.state.left_range
    h.state.right_range s (hs.cut rfl (kept% 4))
  have saved : holds v (a.controls i) := hs.save kept rfl (kept% 52)
  have fin : Live v (a.start pos i) := (Live.refl live.safe).cut live.pc
    ⟨kept _ (by decide) _ (hs.reg _ _ rfl),live.reg _ _ rfl,live.reg _ _ rfl,saved⟩
  exact ⟨v,path,fin⟩

theorem Valid.beginDraw (h : a.Valid) (hp : pos < 2^38) (u : p.Id) (i : ℕ) :
    Moves (p.prog heap) u blank blank M M (a.initialized pos i) (a.guarded pos i) := by
  have hc : Screen.At .gadget (p.prog heap) u := rfl
  have l := h.state.plan.budget
  have pace := h.pace_eq
  have t : taken (bit (Cmp.gt.on 64 false ((pos+a.stride)%2^64) p.limit)) =
      decide (p.limit < pos+a.pace) := by
    rw [taken_bit,h.stride_eq]
    simp only [Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
      Nat.mod_eq_of_lt (show pos+a.pace < 2^64 by omega),
      Nat.mod_eq_of_lt (show p.limit < 2^64 by omega),Int.ofNat_lt]
  unfold guarded
  split
  next ok =>
    rw [decide_eq_false (not_lt.mpr ok)] at t
    have l0 := (left_lo a.state).trans (lowChunk _)
    have l1 := (left_hi h.state).trans (highChunk h.state.left_range.2)
    have r0 := (right_lo h.state).trans (lowChunk _)
    have r1 := (right_hi h.state).trans (highChunk h.state.right_range.2)
    rw [← h.small] at l0 l1
    have gt : AluOp.apply (.setp .gt 32 false) [a.state.i,p.extras] =
        beyond a.state := by
      have := h.state.plan.digits
      have := h.state.plan.count
      rw [beyond,wrap_sub _ _ (by omega)]
      rw [show (p.digits+2^32-p.length)%2^32 = p.extras by unfold Plan.extras;omega]
    rw [← gt] at r0 r1
    have pre : Through (p.prog heap) u blank blank M (a.initialized pos i) M
        (a.fractions pos i) := by
      refine through (path:=.block 6 [] (.branch false (.block 7 [] .stop))) hc ?_
      exact path%[6,congrArg some t,7,rfl,rfl,congrArg some l1,congrArg some l0,
        congrArg some r1,congrArg some r0,rfl,rfl,congrArg some h.stride_eq,
        congrArg some h.small,kept% 49]
    intro s hs
    obtain ⟨v,l,hv⟩ := pre.receive hs M
    obtain ⟨z,r,hz⟩ := h.fractions (M:=M) hc pos i _ hv
    exact ⟨z,l.before r,hz⟩
  next short =>
    rw [decide_eq_true (not_le.mp short)] at t
    refine moves (path:=.read (.block 6 [] (.branch true .stop)) .stop) hc
      (fun _ => Iff.rfl) ?_
    exact path%[6,congrArg some t,rfl,rfl,kept% 44]

theorem Valid.sample {g : Goal p a.state.row} (h : a.Valid) (access : Allows g)
    (f : Source p g.heap a.tape M) (hp : pos < 2^38)
    (tail : ∀ N, (∀ l, ¬p.workspace a.state.row l → M l = N l) →
      Complete g N (Octet.At p (a.delivered (a.sample pos)))) :
    Complete g M (Octet.At p (a.initialized pos)) := by
  apply (h.rounds (n:=p.limit) (pos:=pos) access f (by omega) tail).plain
  intro t s _ hs
  obtain ⟨z,r,hz⟩ := h.beginDraw (heap:=g.heap) (M:=M) hp t (lane t) s hs
  exact ⟨z,r.read (fun _ e => e.elim),hz⟩
end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
