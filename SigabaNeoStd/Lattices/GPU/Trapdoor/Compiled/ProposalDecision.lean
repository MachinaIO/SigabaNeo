import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Refinement
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryTape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVInner
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWorkspace
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Retry

/-!
# The image norm and the status of one proposal

The norm launch writes `4*w` partial sums for each of one or three
planes. The first decision consumes the three words after the white tape. Only an
undecided comparison enters the refinement loop. A shortage during
white sampling still passes through the norm grid and preserves its
failure status. No partial sums, accumulator values or comparison
outcomes are supplied by the caller.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.ProposalDecision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open DecisionFirst (Request Access Controls carries)
open WorkLayout (drawStatus)
open Compiled.Sum.Norm (rowIndex)
open DecisionLoop (Post Notified)
open Transform

set_option exponentiation.threshold 1024

noncomputable section

variable {draw work : Buffer} {heap : List Alloc} {x : Split.Data}
variable {b w : ℕ} {pub : Public w} {t : Secret w} {p : Generated.Coordinates w}
variable {r : Run.Proposal b w}

/-- The three comparison words after the white section of the same tape. -/
def Tail (src : White.Entry.Params) (r : Run.Proposal b w) :=
  ∀ i : Fin 3, src.coins.initialized (White.Entry.machine src).init
    8 (White.Entry.tapeWords src+i.val) (r.2 i).val

/-- A handoff to the first decision. The status comes from the draw,
the sum from the norm grid, and the bound from the prepared key. -/
structure Next (b : ℕ) (key draw work coins : Buffer) (next : List Alloc)
    (src : White.Entry.Params) (white out : Mem) (t : Secret w) : Prop where
  same : carries b w work out (DecisionFirst.machine b w key draw work coins next).init
  status : src.draw.Feeds white draw (DecisionFirst.machine b w key draw work coins next).init
    4 1 (drawStatus w) (drawStatus w)
  access : Access b w key draw work coins next 0
  bound : key.initialized (DecisionFirst.machine b w key draw work coins next).init 8 (rowIndex w)
    (rowBound (flatFin (rowX t)))
  tape : coins.Fits next 24
  separate : draw.slot ≠ work.slot
  distinct : coins.slot ≠ work.slot
  distinctStatus : coins.slot ≠ draw.slot
  words : src.coins.Feeds (White.Entry.machine src).init coins
    (DecisionFirst.machine b w key draw work coins next).init 8 3 (White.Entry.tapeWords src) 0

variable {key coins : Buffer} {src : White.Entry.Params} {next : List Alloc} {white out : Mem}

def request (t : Secret w) (r : Run.Proposal b w) (flag : ℕ) : Request :=
  ⟨flag,rowBound (flatFin (rowX t)),triple r.2⟩

theorem request_row (t : Secret w) (r : Run.Proposal b w) (flag : ℕ) :
    (request t r flag).row = rowBound (flatFin (rowX t)) := rfl

theorem Next.prepared (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (n : Next b key draw work coins next src white out t) (tail : Tail src r)
    (arrived : ∀ j < DecisionFirst.count b, Column b work out j (NormV.product b t p j))
    {flag : ℕ} (current : src.draw.initialized white 4 (drawStatus w) flag) :
    DecisionFirst.Prepared b w key draw work coins next (NormV.squares b t p) (request t r flag) := by
  refine DecisionFirst.fromWorkspace gen hp arrived n.same n.access
    ⟨(request_row t r flag).le.trans (rowBound_le gen),n.tape,n.separate,n.distinct,n.distinctStatus,
      n.status.read (i := 0) (by decide) current,?_,?_⟩
  · rw [request_row]; exact n.bound
  intro i hi
  have word := n.words.tail hi (tail ⟨i,hi⟩)
  interval_cases i <;> exact word

def Tested (t : Secret w) (r : Run.Proposal b w) (p : Generated.Coordinates w)
    (src : White.Entry.Params) (white : Mem) (draw work : Buffer) (heap : List Alloc) (post : Post) :=
  ∃ z, Result (NormV.run b w draw work heap) z ∧
    DecisionLoop.Stored t p draw z.mem ∧
    (∀ j < DecisionFirst.count b, Column b work z.mem j (NormV.product b t p j)) ∧
      (NormV.squares b t p).total b = ∑ i, (Refill.image t p i) ^ 2 ∧
      ∀ (key coins : Buffer) (next : List Alloc),
        Next b key draw work coins next src white z.mem t →
        DecisionLoop.Runs b t p ((NormV.squares b t p).total b) (request t r 0) draw z.mem
          key draw work coins next post

theorem decides (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (tail : Tail src r)
    (flag : (src.draw.initialized white 4 (drawStatus w) 0 ∧ Run.white gen r.1 = some p) ∨
            (src.draw.initialized white 4 (drawStatus w) 1 ∧ Run.white gen r.1 = none))
    (h : NormV.Ready b w draw work heap x) (hx : NormV.Products b x t p)
    {post : Post} (consume : ∀ flag, Retry.Matched (Run.proposal gen r) p flag → Notified w post flag) :
    Tested t r p src white draw work heap post := by
  obtain ⟨z,done,img,arrived⟩ := NormV.inner h gen hp hx
  have total := NormV.total gen hp
  refine ⟨z,done,img,arrived,total,?_⟩
  intro key coins next n
  rcases flag with ⟨ok,live⟩ | ⟨bad,short⟩
  · have first := n.prepared gen hp tail arrived ok
    apply DecisionLoop.live gen hp img first rfl total (request_row _ _ _)
    rcases DecisionLoop.offered gen live (a := request t r 0) rfl total (request_row _ _ _) with
      accepted | rejected
    · exact consume _ (.inl accepted)
    · exact consume _ (.inr (.inr rejected))
  · have first := n.prepared gen hp tail arrived bad
    obtain ⟨y,done,word⟩ := DecisionLoop.failed first (by change (1:ℕ) ≠ 0; decide)
      (DecisionFirst.squares_nonneg total)
      (DecisionFirst.scaled_lt (DecisionFirst.squares_lt gen hp total))
    refine ⟨y,done,1,word,?_⟩
    exact consume 1 (.inr (.inl ⟨DecisionLoop.shortage gen short,rfl⟩)) _ _ word

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.ProposalDecision
