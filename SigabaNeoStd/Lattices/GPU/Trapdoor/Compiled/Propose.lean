import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ProposalForward
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ProposalDecision
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ProposalTape

/-!
# Compiled proposal, including the cached public product

The two transform grids that follow the lift in the controller use the
same transformed rows. The public inverse goes to the proposal before
the workspace is reused. The continuation receives the actual buffers
and the status read by the host. Its hypotheses include no particular
decision, norm, partial sum or product value.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Propose
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform SigabaNeo.Lattices.Trapdoor.MP12 Profile ImageProduct
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
open Compiled.Sum
open Sum.DecisionFirst (drawStatus)

noncomputable section

variable {pub : Public 31} {t : Secret 31} {x : Generated.Coordinates 31}
  {r : Run.Proposal 2 31} {src : White.Entry.Params} {lo hi : Buffer} {M W : Mem}

/-- The work views that reach the norm grid after the second inverse. -/
def Norm (t : Secret 31) (r : Run.Proposal 2 31) (x : Generated.Coordinates 31)
    (src : White.Entry.Params) (W : Mem) (lo hi : Buffer) (M : Mem) (post : DecisionLoop.Post) : Prop :=
  ∀ (draw work : Buffer) (heap : List Alloc),
    (NormV.launch 31 draw work heap).Admits norm_v_kernel →
    draw.Fits heap (16*(85760+31744)) → work.Fits heap (16*(349184+124)) →
    draw.addr%16 = 0 → draw.slot ≠ work.slot →
    lo.Feeds M work (NormV.machine 2 31 draw work heap).init 4 31744 0 698368 →
    hi.Feeds M work (NormV.machine 2 31 draw work heap).init 4 31744 0 1047552 →
    ProposalDecision.Tested t r x src W draw work heap post

/-- The conjugate product reads the first 136 rows of the proposal and
adds the last 31 rows in place. -/
def Image (t : Secret 31) (r : Run.Proposal 2 31) (x : Generated.Coordinates 31)
    (src : White.Entry.Params) (W : Mem) (lo hi : Buffer) (M : Mem) (post : DecisionLoop.Post) : Prop :=
  ∀ b : Product.Batch 31 136 1 2, b.Ready →
    b.op = .conjugate → b.opR = .direct → b.acc = true →
    SecretWords (b.left.buf 0) b.job.prog.init mainTable t →
    SecretWords (b.left.buf 1) b.job.prog.init auxTable t →
    lo.Feeds M (b.right.buf 0) b.job.prog.init 4 (136*1024) 0 0 →
    hi.Feeds M (b.right.buf 1) b.job.prog.init 4 (136*1024) 0 0 →
    lo.Feeds M (b.add.buf 0) b.job.prog.init 4 (31*1024) (136*1024) 0 →
    hi.Feeds M (b.add.buf 1) b.job.prog.init 4 (31*1024) (136*1024) 0 →
    Maximum.Executes b.job.prog b.job.visible (fun z =>
      ∀ n : Ntt.Pair 31, n.Ready false →
        (b.dst.buf 0).Feeds z.mem n.lo.src (n.start false) 4 (31*1024) 0 0 →
        (b.dst.buf 1).Feeds z.mem n.hi.src (n.start false) 4 (31*1024) 0 0 →
        ∃ s, Result (Ntt.machine 31 2 n.packed n.heap false) s ∧
          Norm t r x src W n.lo.dst n.hi.dst s.mem post)

/-- The status survives the intervening array computations. -/
def Flag (gen : Generated 2 pub t) (r : Run.Proposal 2 31)
    (x : Generated.Coordinates 31) (src : White.Entry.Params) (W : Mem) :=
  (src.draw.initialized W 4 drawStatus 0 ∧ Run.white gen r.1 = some x) ∨
  (src.draw.initialized W 4 drawStatus 1 ∧ Run.white gen r.1 = none)

theorem image (gen : Generated 2 pub t) (hp : ∀ i, |(x i : ℝ)| ≤ 8*S 2)
    (tail : ProposalDecision.Tail src r) (flag : Flag gen r x src W)
    (lower : Rows lo M mainTable (stored 2013265921 x))
    (upper : Rows hi M auxTable (stored 1811939329 x))
    {post : DecisionLoop.Post} (consume : ∀ s, Retry.Matched (Run.proposal gen r) x s →
      DecisionLoop.Notified 31 post s) :
    Image t r x src W lo hi M post := by
  intro b ready op opR acc main aux topLo topHi addLo addHi
  apply (ImageProduct.image b ready op opR acc main aux (lower.top topLo) (upper.top topHi)
    (lower.bottom addLo) (upper.bottom addHi)).map
  intro z inv n ok feedLo feedHi
  obtain ⟨s,done,out⟩ := inv n ok feedLo feedHi
  refine ⟨s,done,?_⟩
  intro draw work heap admit proposal target align apart first second
  obtain ⟨f,input,products⟩ := ImageProduct.norm out admit proposal target align apart first second
  exact ProposalDecision.decides gen hp tail flag input products consume

/-- The physical views passed to the online phase on acceptance. -/
abbrev Continue := Buffer → Mem → Buffer → Mem → DecisionLoop.Post

/-- The host retains the proposal and the cached public product. -/
def Products (pub : Public 31) (t : Secret 31) (r : Run.Proposal 2 31)
    (x : Generated.Coordinates 31) (src : White.Entry.Params) (W : Mem) (lo hi : Buffer) (M : Mem)
    (post : Continue) :=
  ∀ b : Product.Vector 1 (136+31), b.Ready → b.op = .direct →
    Rows (b.left.buf 0) b.job.prog.init mainTable pub →
    lo.Feeds M (b.right.buf 0) b.job.prog.init 4 (167*1024) 0 0 →
    Maximum.Executes b.job.prog b.job.visible (fun s =>
      b.Restore (fun dst mem => Cached dst mem pub x ∧
        Image t r x src W lo hi M (post src.draw W dst mem)) s.mem)

/-- A single allocation contains the white tape followed by the
three-word comparison coin. The latter survives until decision_first. -/
structure Input (p : White.Entry.Params) (f : Tape) : Prop extends White.Ready p f where
  base : p.base = 2
  width : p.width = 31
  span : p.coins.Fits p.heap (8*(White.Entry.tapeWords p+3))
  tail : ∀ i : Fin 3, p.coins.initialized (White.Entry.machine p).init
    8 (White.Entry.tapeWords p+i.val) (f (White.Entry.tapeWords p+i.val)).val

/-- One proposal in the sequence of 128, on its own subwindow of the full tape. -/
def Executes (pub : Public 31) (t : Secret 31) (r : Run.Proposal 2 31)
    (p : White.Entry.Params) (post : Continue) :=
  ∃ W : WriteSet, (∀ l, W l → White.writable p l) ∧
    Maximum.Executes (White.Entry.machine p) W (fun z =>
      ∃ x : Generated.Coordinates 31, White.Words p.draw z.mem x ∧
        ∀ (src dst : Buffer) (heap : List Alloc), Lift.Placement src dst heap →
          p.draw.Feeds z.mem src ((Lift.launch src dst heap).init lift_kernel) 8 171008 0 0 →
          ∃ y, Result ((Lift.launch src dst heap).prog lift_kernel) y ∧
            ∀ n : Ntt.Pair (136+31), n.Ready true →
              dst.Feeds y.mem n.lo.src (n.start true) 4 (167*1024) 0 0 →
              dst.Feeds y.mem n.hi.src (n.start true) 4 (167*1024) 349184 0 →
              ∃ s, Result (Ntt.machine (136+31) 2 n.packed n.heap true) s ∧
                Products pub t r x p z.mem n.lo.dst n.hi.dst s.mem post)

theorem run (gen : Generated 2 pub t) {f : Tape} {p : White.Entry.Params}
    (draw : Input p f)
    (read : Layout.proposal 2 31 (f.window 0 (Layout.perturbWords 2 31)) = r)
    {post : Continue}
    (consume : ∀ (x : Generated.Coordinates 31) (src : Buffer) (M : Mem),
      White.Words src M x → ∀ (dst : Buffer) (N : Mem), Cached dst N pub x →
        ∀ flag, Retry.Matched (Run.proposal gen r) x flag →
          DecisionLoop.Notified 31 (post src M dst N) flag) :
    Executes pub t r p post := by
  obtain ⟨W,subset,launch⟩ := White.lift gen draw.toReady draw.base draw.width
  refine ⟨W,subset,launch.map ?_⟩
  rintro z ⟨x,hp,words,flag,lift⟩
  have tail : ProposalDecision.Tail p r := by
    have hd := Finish.proposal_decision (p := p) (by rw [draw.base]) f
    rw [draw.base,draw.width] at hd
    have hw := (congrArg Prod.snd read.symm).trans hd
    intro i
    rw [hw]
    exact draw.tail i
  have reported : Flag gen r x p z.mem := by
    have hw : r.1 = White.tapes 2 31 f := (congrArg Prod.fst read.symm).trans (Finish.proposal_white 2 31 f)
    unfold Flag
    rw [hw]
    have hs : White.Overflow.status p = p.draw.maximum 4 drawStatus (.inl rfl) := by
      unfold White.Overflow.status
      congr 1
      rw [draw.width]
      rfl
    rw [hs] at flag
    rcases flag with ⟨ok,e⟩ | ⟨bad,e⟩
    · exact .inl ⟨(Buffer.maximum_has _ _).mp ok,e⟩
    · exact .inr ⟨(Buffer.maximum_has _ _).mp bad,e⟩
  refine ⟨x,words,?_⟩
  intro src dst heap legal transfer
  obtain ⟨y,result,data⟩ := lift src dst heap legal transfer
  refine ⟨y,result,?_⟩
  intro n ok lo hi
  obtain ⟨s,done,main,aux⟩ := forward data n ok lo hi
  refine ⟨s,done,?_⟩
  intro b ready op key next
  apply (cache main b ready op key next).map
  intro u restored
  exact restored.map fun dst mem result =>
    ⟨result,image gen hp tail reported main aux (consume x _ _ words dst mem result)⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Propose
