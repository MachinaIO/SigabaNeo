import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ImageProduct
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteLift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ProposalCache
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
open WorkLayout (drawStatus pitch imageIndex)
open ProposalCache (Cached)

noncomputable section

variable {base w : ℕ} {pub : Public w} {t : Secret w} {x : Generated.Coordinates w}
  {r : Run.Proposal base w} {src : White.Entry.Params} {lo hi : Buffer} {M W : Mem}

/-- The work views that reach the norm grid after the second inverse. -/
def Norm (t : Secret w) (r : Run.Proposal base w) (x : Generated.Coordinates w)
    (src : White.Entry.Params) (W : Mem) (lo hi : Buffer) (M : Mem) (post : DecisionLoop.Post) : Prop :=
  ∀ (draw work : Buffer) (heap : List Alloc),
    (NormV.launch w draw work heap).Admits (NormV.selected base w) →
    draw.Fits heap (16*(imageIndex w+w*1024)) →
    work.Fits heap (16*(pitch base w+4*w*DecisionFirst.count base)) →
    draw.addr%16 = 0 → draw.slot ≠ work.slot →
    lo.Feeds M work (NormV.run base w draw work heap).init 4
      (w*Lifting.components base*1024) 0 (2*pitch base w) →
    hi.Feeds M work (NormV.run base w draw work heap).init 4
      (w*Lifting.components base*1024) 0 (3*pitch base w) →
    ProposalDecision.Tested t r x src W draw work heap post

/-- The conjugate product reads the first 136 rows of the proposal and
adds the last w rows in place. -/
def Image (t : Secret w) (r : Run.Proposal base w) (x : Generated.Coordinates w)
    (src : White.Entry.Params) (W : Mem) (lo hi : Buffer) (M : Mem) (post : DecisionLoop.Post) : Prop :=
  ∀ b : Product.Batch w 136 (Lifting.components base) 2, b.Ready →
    b.op = .conjugate → b.opR = .direct → b.acc = true →
    SecretWords (b.left.buf 0) b.job.prog.init mainTable t →
    SecretWords (b.left.buf 1) b.job.prog.init auxTable t →
    lo.Feeds M (b.right.buf 0) b.job.prog.init 4 (136*Lifting.components base*1024) 0 0 →
    hi.Feeds M (b.right.buf 1) b.job.prog.init 4 (136*Lifting.components base*1024) 0 0 →
    lo.Feeds M (b.add.buf 0) b.job.prog.init 4 (w*Lifting.components base*1024) (136*Lifting.components base*1024) 0 →
    hi.Feeds M (b.add.buf 1) b.job.prog.init 4 (w*Lifting.components base*1024) (136*Lifting.components base*1024) 0 →
    Maximum.Executes b.job.prog b.job.visible (fun z =>
      ∀ n : Ntt.Pair (w*Lifting.components base), n.Ready false →
        (b.dst.buf 0).Feeds z.mem n.lo.src (n.start false) 4 (w*Lifting.components base*1024) 0 0 →
        (b.dst.buf 1).Feeds z.mem n.hi.src (n.start false) 4 (w*Lifting.components base*1024) 0 0 →
        ∃ s, Result (Ntt.machine (w*Lifting.components base) 2 n.packed n.heap false) s ∧
          Norm t r x src W n.lo.dst n.hi.dst s.mem post)

/-- The status survives the intervening array computations. -/
def Flag (gen : Generated base pub t) (r : Run.Proposal base w)
    (x : Generated.Coordinates w) (src : White.Entry.Params) (W : Mem) :=
  (src.draw.initialized W 4 (drawStatus w) 0 ∧ Run.white gen r.1 = some x) ∨
  (src.draw.initialized W 4 (drawStatus w) 1 ∧ Run.white gen r.1 = none)

theorem image (gen : Generated base pub t) (hp : ∀ i, |(x i : ℝ)| ≤ 8*S base)
    (tail : ProposalDecision.Tail src r) (flag : Flag gen r x src W)
    (lower : Columns base w lo M mainTable x)
    (upper : Columns base w hi M auxTable x)
    {post : DecisionLoop.Post} (consume : ∀ s, Retry.Matched (Run.proposal gen r) x s →
      DecisionLoop.Notified w post s) :
    Image t r x src W lo hi M post := by
  intro b ready op opR acc main aux topLo topHi addLo addHi
  apply (ProposalImage.columns b ready op opR acc main aux lower upper
    topLo topHi addLo addHi).map
  intro z inv n ok feedLo feedHi
  obtain ⟨s,done,out⟩ := inv n ok feedLo feedHi
  refine ⟨s,done,?_⟩
  intro draw work heap admit proposal target align apart first second
  obtain ⟨f,input,products⟩ := ImageProduct.norm out gen.digits admit proposal target align apart first second
  exact ProposalDecision.decides gen hp tail flag input products consume

/-- The physical views passed to the online phase on acceptance. -/
abbrev Continue := Buffer → Mem → Buffer → Mem → DecisionLoop.Post

/-- The host retains the proposal and the cached public product. -/
def Products (pub : Public w) (t : Secret w) (r : Run.Proposal base w)
    (x : Generated.Coordinates w) (src : White.Entry.Params) (W : Mem) (lo hi : Buffer) (M : Mem)
    (post : Continue) :=
  ∀ b : Product.Batch 1 (136+w) (Lifting.components base) 1, b.Ready →
    b.op = .direct → b.opR = .direct → b.acc = false →
    Rows (b.left.buf 0) b.job.prog.init mainTable pub →
    lo.Feeds M (b.right.buf 0) b.job.prog.init 4 (rows base w*1024) 0 0 →
    Maximum.Executes b.job.prog b.job.visible (fun s =>
      ProposalCache.Restore base (b.dst.buf 0) s.mem (fun dst mem => Cached base dst mem pub x ∧
        Image t r x src W lo hi M (post src.draw W dst mem)))

/-- A single allocation contains the white tape followed by the
three-word comparison coin. The latter survives until decision_first. -/
structure Input (b w : ℕ) (p : White.Entry.Params) (f : Tape) : Prop extends White.Ready p f where
  base : p.base = b
  width : p.width = w
  span : p.coins.Fits p.heap (8*(White.Entry.tapeWords p+3))
  tail : ∀ i : Fin 3, p.coins.initialized (White.Entry.machine p).init
    8 (White.Entry.tapeWords p+i.val) (f (White.Entry.tapeWords p+i.val)).val

/-- One proposal in the sequence of 128, on its own subwindow of the full tape. -/
def Executes (pub : Public w) (t : Secret w) (r : Run.Proposal base w)
    (p : White.Entry.Params) (post : Continue) :=
  ∃ W : WriteSet, (∀ l, W l → White.writable p l) ∧
    Maximum.Executes (White.Entry.machine p) W (fun z =>
      ∃ x : Generated.Coordinates w, White.Words p.draw z.mem x ∧
        ∀ (src dst : Buffer) (heap : List Alloc), Lift.Grid.Placement base w src dst heap →
          p.draw.Feeds z.mem src (Lift.Grid.machine base w src dst heap).init 8 ((136+w)*1024) 0 0 →
          ∃ y, Result (Lift.Grid.machine base w src dst heap) y ∧
            ∀ n : Ntt.Pair (rows base w), n.Ready true →
              dst.Feeds y.mem n.lo.src (n.start true) 4 (rows base w*1024) 0 0 →
              dst.Feeds y.mem n.hi.src (n.start true) 4 (rows base w*1024) (pitch base w) 0 →
              ∃ s, Result (Ntt.machine (rows base w) 2 n.packed n.heap true) s ∧
                Products pub t r x p z.mem n.lo.dst n.hi.dst s.mem post)

theorem run (gen : Generated base pub t) {f : Tape} {p : White.Entry.Params}
    (draw : Input base w p f)
    (read : Layout.proposal base w (f.window 0 (Layout.perturbWords base w)) = r)
    {post : Continue}
    (consume : ∀ (x : Generated.Coordinates w) (src : Buffer) (M : Mem),
      White.Words src M x → ∀ (dst : Buffer) (N : Mem), Cached base dst N pub x →
        ∀ flag, Retry.Matched (Run.proposal gen r) x flag →
          DecisionLoop.Notified w (post src M dst N) flag) :
    Executes pub t r p post := by
  obtain ⟨W,subset,launch⟩ := White.lift gen draw.toReady draw.base draw.width
  refine ⟨W,subset,launch.map ?_⟩
  rintro z ⟨x,hp,words,flag,lift⟩
  have tail : ProposalDecision.Tail p r := by
    have hd := Finish.proposal_decision (p := p) (by rw [draw.base]; exact gen.base) f
    rw [draw.base,draw.width] at hd
    have hw := (congrArg Prod.snd read.symm).trans hd
    intro i
    rw [hw]
    exact draw.tail i
  have reported : Flag gen r x p z.mem := by
    have hw : r.1 = White.tapes base w f := (congrArg Prod.fst read.symm).trans (Finish.proposal_white base w f)
    unfold Flag
    rw [hw]
    have hs : White.Overflow.status p = p.draw.maximum 4 (drawStatus w) (.inl rfl) := by
      unfold White.Overflow.status
      congr 1
      rw [draw.width]
    rw [hs] at flag
    rcases flag with ⟨ok,e⟩ | ⟨bad,e⟩
    · exact .inl ⟨(Buffer.maximum_has _ _).mp ok,e⟩
    · exact .inr ⟨(Buffer.maximum_has _ _).mp bad,e⟩
  refine ⟨x,words,?_⟩
  intro src dst heap legal transfer
  obtain ⟨y,result,data⟩ := lift src dst heap legal transfer
  refine ⟨y,result,?_⟩
  intro n ok lo hi
  obtain ⟨s,done,main,aux,cache⟩ := ProposalCache.launch data (Lifting.proposal_bound hp) n ok lo hi
  refine ⟨s,done,?_⟩
  intro b ready op opR acc key next
  apply (cache pub b ready op opR acc key next).map
  intro u restored
  exact ProposalCache.Restore.map restored fun dst mem result =>
    ⟨result,image gen hp tail reported main aux (consume x _ _ words dst mem result)⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Propose
