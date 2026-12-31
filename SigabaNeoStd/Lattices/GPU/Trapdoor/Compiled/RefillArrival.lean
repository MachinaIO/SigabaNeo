import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResumeTransfer
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitInputs

/-!
# From an advanced digit array to the next comparison

The dot grid reads the saved image and the advanced planes. It leaves the
coin and the saved accumulator intact for the decision launch. The latter
receives the tile sums actually computed by this grid. On every scheduling
of the decision it returns its status and, on a tie, the next saved frame.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionLoop
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open DecisionFirst (Request statusOf combined threadZero drawStatus rowIndex)
open DecisionFirst.Save (coinIndex sumIndex)

set_option exponentiation.threshold 1024

noncomputable section

variable {pub : Public 31} {t : Secret 31} {p : Generated.Coordinates 31}
  {a : Request} {f : DecisionFirst.Data} {j : ℕ} {v : ℤ}
  {src prev draw work : Buffer} {M K N : Mem} {bits : BitVec (264*(31*1024))}

def Stored (t : Secret 31) (p : Generated.Coordinates 31) (src : Buffer) (M : Mem) :=
  ∀ i : Fin (31*1024), available src M (85760+i.val) (Refill.image t p (Gates.cellOrder 31 i))

/-- Placement and continuity across the intervening digit and NTT launches.
Only the row bound is supplied by the prepared key. -/
structure Placement (d : Site) (dot : List Alloc) (row : ℕ)
    (src : Buffer) (M : Mem) (draw work : Buffer) (N : Mem) (prev : Buffer) (K : Mem) : Prop where
  admit : (Dot.launch 31 d.draw d.work dot).Admits dot_kernel
  proposal : d.draw.Fits dot (16*(85760+31744))
  target : d.work.Fits dot (16*(349184+1364))
  aligned : d.draw.addr % 16 = 0
  apart : d.draw.slot ≠ d.work.slot
  distinct : d.key.slot ≠ d.work.slot
  feed : src.Feeds M d.draw (Dot.machine 2 31 d.draw d.work dot).init 8 (2*31744) (2*85760) (2*85760)
  digits : prev.Feeds K d.work (Dot.machine 2 31 d.draw d.work dot).init 4 698368 0 0
  flag : draw.Feeds N d.draw (Dot.machine 2 31 d.draw d.work dot).init 4 1 drawStatus drawStatus
  coin : work.Feeds N d.work (Dot.machine 2 31 d.draw d.work dot).init 8 3 coinIndex coinIndex
  sums : work.Feeds N d.work (Dot.machine 2 31 d.draw d.work dot).init 4 19 sumIndex sumIndex
  bound : d.key.initialized (Dot.machine 2 31 d.draw d.work dot).init 8 rowIndex row

/-- Invariant just before the dot grid. The decision launch will replace
the partials. The accumulator and the tail are those saved last time. -/
structure Valid (t : Secret 31) (p : Generated.Coordinates 31) (v : ℤ)
    (a : Request) (j : ℕ) : Prop where
  model : Refill.Model 2 t p (j+1) (frame t p v (refining a) j) (refining a)
  small : (frame t p v (refining a) j).sum < 2^352

theorem start (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (ht : f.total = ∑ i, (Refill.image t p i) ^ 2)
    (hr : a.row = rowBound (flatFin (rowX t))) (tie : f.answer a = none) :
    Valid t p f.total a 0 := by
  refine ⟨Refill.Model.start gen hp ht hr (first_small tie) rfl rfl,?_⟩
  have lt := DecisionFirst.squares_lt gen hp ht
  have small : f.total.toNat < 2^112 := by omega
  change f.total.toNat*2^208 < 2^352
  calc f.total.toNat*2^208 < 2^112*2^208 := Nat.mul_lt_mul_of_pos_right small (by positivity)
    _ ≤ 2^352 := by norm_num

/-- The frame of round `j+1` carries the tile sums of its own dot launch. -/
theorem frame_eta (t : Secret 31) (p : Generated.Coordinates 31) (v : ℤ) (a : Request) (j : ℕ) :
    Refill.Data.mk (frame t p v a j).sum (frame t p v a j).tail (Refill.dotParts 2 t p (j+1)) =
      frame t p v a j := by
  cases j <;> rfl

/-- The actual proposal pointer, workspace, memory and read-back word. -/
abbrev Continue := Buffer → Buffer → Mem → ℕ → Prop

def Compare (t : Secret 31) (p : Generated.Coordinates 31) (v : ℤ) (a : Request) (j : ℕ)
    (src : Buffer) (M : Mem) (draw work : Buffer) (N : Mem) (prev : Buffer) (K : Mem)
    (post : Continue) :=
  ∀ (d : Site) (dot : List Alloc), Placement d dot a.row src M draw work N prev K →
    ∃ z, Result (Dot.machine 2 31 d.draw d.work dot) z ∧
      (Refill.Carries d.key d.draw d.work z.mem
        (Refill.machine d.key d.draw d.work (j+1) d.heap).init →
      Refill.Launch d.key d.draw d.work (j+1) d.heap →
      let g := frame t p v (refining a) j
      Maximum.Executes (Refill.machine d.key d.draw d.work (j+1) d.heap)
        (combined (Refill.updated d.draw d.work (j+1) (g.acc 11) g (refining a)) threadZero)
        (fun y => ∃ flag, d.draw.initialized y.mem 4 drawStatus flag ∧ post d.draw d.work y.mem flag))

theorem compare (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (image : Stored t p src M) (valid : Valid t p f.total a j)
    (resume : Resumes t p f.total a j draw work N)
    (digits : Digits.Represents 2 prev K (Refill.planes 2 t p (j+1)) bits)
    {post : Continue}
    (consume : ∀ (b w : Buffer) (Y : Mem),
      b.initialized Y 4 drawStatus (status (answers t p f a) (j+1)) →
      Valid t p f.total a (j+1) →
      (answers t p f a (j+1) = none → Resumes t p f.total a (j+1) b w Y) →
      post b w Y (status (answers t p f a) (j+1))) :
    Compare t p f.total a j src M draw work N prev K post := by
  intro d dot h
  have saved := resume _ _ _ _ h.flag h.coin h.sums h.bound
  obtain ⟨x,input,hx,ha⟩ :=
    Dot.received (base := 2) (by decide : 31 ≤ 60) h.admit h.proposal h.target h.aligned h.apart image h.feed digits h.digits
  obtain ⟨k,dec,z,done,-,-,next⟩ :=
    Refill.fromDot gen hp rfl input hx ha h.distinct valid.model valid.small saved
  rw [dot_ptx_decoded,Option.some.injEq] at dec
  subst k
  refine ⟨z,done,?_⟩
  intro carry launch
  obtain ⟨inp,mod,parts,-,-,-,-,later⟩ := next d.heap carry launch
  rw [frame_eta t p f.total (refining a) j] at inp mod parts later
  obtain ⟨after,lt⟩ := later (frame t p f.total (refining a) (j+1)) rfl rfl
  obtain ⟨eq,entryId,he,run⟩ := round gen hp le_rfl mod inp rfl parts
  rw [decision_refill_ptx_decoded,Option.some.injEq] at he
  subst entryId
  have same : Refill.outcome (j+1) ((frame t p f.total (refining a) j).acc 11)
      (frame t p f.total (refining a) j) (refining a) = answers t p f a (j+1) := eq
  rw [same] at run
  apply run.map
  intro y reply
  refine ⟨_,reply.1,consume d.draw d.work y.mem reply.1 ⟨after,lt⟩ ?_⟩
  intro tie key' draw' work' fresh
  exact refill_resume tie reply

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionLoop
