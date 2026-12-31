import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Refinement
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryTape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVInner
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWorkspace
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Retry

/-!
# The image norm and the status of one proposal

The norm launch writes 124 partial sums for the first decision. The
decision consumes the three words after the white tape. Only an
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
open DecisionFirst (Request Access Controls carries drawStatus rowIndex)
open DecisionLoop (Post Notified)
open Transform

set_option exponentiation.threshold 1024

noncomputable section

variable {draw work : Buffer} {heap : List Alloc} {x : NormV.Data}

/-- The first decision's data for the partials found in the workspace. -/
abbrev data (parts : ℕ → ℤ) : DecisionFirst.Data := ⟨0,parts⟩

/-- `norm_v_kernel` on the lifted products of one proposal. The memory it
leaves holds the image `Xᵀ p` and 124 partials whose reduction is the
squared norm of that image. -/
theorem norm {w : ℕ} {pub : Public w} {t : Secret w} {p : Generated.Coordinates w}
    (hw : w = 31) (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (h : NormV.Input 2 31 draw work heap x) (hx : x.ofProducts t p) :
    ∃ d, decodeEntry norm_vArt = some d ∧
      ∃ z, Result ((NormV.launch 31 draw work heap).prog d) z ∧
      (∀ i : Fin (w*1024), available draw z.mem (85760+i.val)
        (((flatFin (rowX t))ᵀ *ᵥ p) (Gates.cellOrder w i))) ∧
      ∃ parts : ℕ → ℤ, (∀ k < 124, available work z.mem (349184+k) (parts k)) ∧
        (∀ k, 124 ≤ k → parts k = 0) ∧ (∀ k, |parts k| ≤ 2^108) ∧
        (data parts).total = ∑ i, (Refill.image t p i) ^ 2 := by
  subst w
  have hm := Lifting.image_bound gen hp
  have eq := NormV.image gen hp hx
  obtain ⟨z,go⟩ := NormV.execute h
  refine ⟨_,norm_v_ptx_decoded,z,go.finished,?_,?_⟩
  · intro i
    rw [← eq i]
    exact NormV.values go (by omega)
  have hc := NormV.column h hm eq go
  obtain ⟨parts,valid,pad,bd,total⟩ := hc.reduce gen.digits (by
    intro i
    rw [abs_mul]
    exact (mul_le_mul (hm i) (hm i) (abs_nonneg _) (by norm_num)).trans
      (by rw [show Decision.shift 2 = 0 from rfl]; norm_num))
  refine ⟨parts,by simpa only [Nat.mul_zero,Nat.zero_add] using! valid,pad,bd,?_⟩
  rw [DecisionFirst.total_eq pad]
  simpa only [pow_two] using total

variable {pub : Public 31} {t : Secret 31} {p : Generated.Coordinates 31}
variable {r : Run.Proposal 2 31}

/-- The three comparison words after the white section of the same tape. -/
def Tail (src : White.Entry.Params) (r : Run.Proposal 2 31) :=
  ∀ i : Fin 3, src.coins.initialized (White.Entry.machine src).init
    8 (White.Entry.tapeWords src+i.val) (r.2 i).val

/-- A handoff to the first decision. The status comes from the draw,
the sum from the norm grid, and the bound from the prepared key. -/
structure Next (key draw work coins : Buffer) (next : List Alloc)
    (src : White.Entry.Params) (white out : Mem) (t : Secret 31) : Prop where
  same : carries work out (DecisionFirst.machine key draw work coins next).init
  status : src.draw.Feeds white draw (DecisionFirst.machine key draw work coins next).init
    4 1 drawStatus drawStatus
  access : Access key draw work coins next 0
  bound : key.initialized (DecisionFirst.machine key draw work coins next).init 8 rowIndex
    (rowBound (flatFin (rowX t)))
  tape : coins.Fits next 24
  separate : draw.slot ≠ work.slot
  distinct : coins.slot ≠ work.slot
  distinctStatus : coins.slot ≠ draw.slot
  words : src.coins.Feeds (White.Entry.machine src).init coins
    (DecisionFirst.machine key draw work coins next).init 8 3 (White.Entry.tapeWords src) 0

variable {key coins : Buffer} {src : White.Entry.Params} {next : List Alloc} {white out : Mem}

def request {w : ℕ} (t : Secret w) (r : Run.Proposal 2 w) (flag : ℕ) : Request :=
  ⟨flag,rowBound (flatFin (rowX t)),triple r.2⟩

theorem request_row {w : ℕ} (t : Secret w) (r : Run.Proposal 2 w) (flag : ℕ) :
    (request t r flag).row = rowBound (flatFin (rowX t)) := rfl

theorem Next.prepared (gen : Generated 2 pub t)
    (n : Next key draw work coins next src white out t) (tail : Tail src r)
    {parts : ℕ → ℤ} (arrived : ∀ i < 124, available work out (349184+i) (parts i))
    {flag : ℕ} (current : src.draw.initialized white 4 drawStatus flag) :
    DecisionFirst.Prepared key draw work coins next (data parts) (request t r flag) := by
  refine DecisionFirst.fromWorkspace arrived n.same n.access
    ⟨(request_row t r flag).le.trans (rowBound_le gen),n.tape,n.separate,n.distinct,n.distinctStatus,
      n.status.read (i := 0) (by decide) current,?_,?_⟩
  · rw [request_row]; exact n.bound
  intro i hi
  have word := n.words.tail hi (tail ⟨i,hi⟩)
  interval_cases i <;> exact word

def Tested (t : Secret 31) (r : Run.Proposal 2 31) (p : Generated.Coordinates 31)
    (src : White.Entry.Params) (white : Mem) (draw work : Buffer) (heap : List Alloc) (post : Post) :=
  ∃ z, Result (NormV.machine 2 31 draw work heap) z ∧
    DecisionLoop.Stored t p draw z.mem ∧
    ∃ parts : ℕ → ℤ, (∀ k < 124, available work z.mem (349184+k) (parts k)) ∧
      (data parts).total = ∑ i, (Refill.image t p i) ^ 2 ∧
      ∀ (key coins : Buffer) (next : List Alloc),
        Next key draw work coins next src white z.mem t →
        DecisionLoop.Runs t p (data parts).total (request t r 0) draw z.mem
          key draw work coins next post

theorem decides (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (tail : Tail src r)
    (flag : (src.draw.initialized white 4 drawStatus 0 ∧ Run.white gen r.1 = some p) ∨
            (src.draw.initialized white 4 drawStatus 1 ∧ Run.white gen r.1 = none))
    (h : NormV.Input 2 31 draw work heap x) (hx : x.ofProducts t p)
    {post : Post} (consume : ∀ flag, Retry.Matched (Run.proposal gen r) p flag → Notified 31 post flag) :
    Tested t r p src white draw work heap post := by
  obtain ⟨d,dec,z,done,img,parts,arrived,-,-,total⟩ := norm rfl gen hp h hx
  rw [norm_v_ptx_decoded,Option.some.injEq] at dec
  subst d
  refine ⟨z,done,img,parts,arrived,total,?_⟩
  intro key coins next n
  rcases flag with ⟨ok,live⟩ | ⟨bad,short⟩
  · have first := n.prepared gen tail arrived ok
    apply DecisionLoop.live gen hp img first rfl total (request_row _ _ _)
    rcases DecisionLoop.offered gen live (a := request t r 0) rfl total (request_row _ _ _) with
      accepted | rejected
    · exact consume _ (.inl accepted)
    · exact consume _ (.inr (.inr rejected))
  · have first := n.prepared gen tail arrived bad
    obtain ⟨y,done,word⟩ := DecisionLoop.failed first (by change (1:ℕ) ≠ 0; decide)
      (DecisionFirst.squares_nonneg total)
      ((DecisionFirst.squares_lt gen hp total).trans (by decide : (2:ℤ)^112 < 2^127))
    refine ⟨y,done,1,word,?_⟩
    exact consume 1 (.inr (.inl ⟨DecisionLoop.shortage gen short,rfl⟩)) _ _ word

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.ProposalDecision
