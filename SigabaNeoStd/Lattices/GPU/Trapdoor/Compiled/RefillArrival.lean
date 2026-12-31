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
open DecisionFirst (Request statusOf combined threadZero)
open WorkLayout (pitch imageIndex coinIndex sumIndex drawStatus)
open Norm (rowIndex)

set_option exponentiation.threshold 1024

noncomputable section

variable {b w : ℕ} {pub : Public w} {t : Secret w} {p : Generated.Coordinates w}
  {a : Request} {f : DecisionFirst.Data} {j : ℕ} {v : ℤ}
  {src prev draw work : Buffer} {M K N : Mem} {bits : BitVec (264*(w*1024))}

/-- The signed image left by the proposal norm launch, in launch order. -/
def Stored (t : Secret w) (p : Generated.Coordinates w) (src : Buffer) (M : Mem) :=
  ∀ i : Fin (w*1024),
    available src M (imageIndex w+i.val) (Refill.image t p (Gates.cellOrder w i))

/-- Placement and continuity across the intervening digit and NTT launches.
Only the row bound is supplied by the prepared key. -/
structure Placement (b w : ℕ) (d : Site) (dot : List Alloc) (row : ℕ)
    (src : Buffer) (M : Mem) (draw work : Buffer) (N : Mem) (prev : Buffer) (K : Mem) : Prop where
  width : w ≤ 60
  admit : (Dot.launch w d.draw d.work dot).Admits (Dot.kernel b w)
  proposal : d.draw.Fits dot (16*(imageIndex w+w*1024))
  target : d.work.Fits dot (16*(pitch b w+44*w))
  aligned : d.draw.addr % 16 = 0
  apart : d.draw.slot ≠ d.work.slot
  distinct : d.key.slot ≠ d.work.slot
  feed : src.Feeds M d.draw (Dot.machine b w d.draw d.work dot).init 8 (2*(w*1024))
    (2*imageIndex w) (2*imageIndex w)
  digits : prev.Feeds K d.work (Dot.machine b w d.draw d.work dot).init 4 (2*pitch b w) 0 0
  flag : draw.Feeds N d.draw (Dot.machine b w d.draw d.work dot).init 4 1
    (drawStatus w) (drawStatus w)
  coin : work.Feeds N d.work (Dot.machine b w d.draw d.work dot).init 8 3
    (coinIndex b w) (coinIndex b w)
  sums : work.Feeds N d.work (Dot.machine b w d.draw d.work dot).init 4 19
    (sumIndex b w) (sumIndex b w)
  bound : d.key.initialized (Dot.machine b w d.draw d.work dot).init 8 (rowIndex w) row

/-- Invariant just before the dot grid. The decision launch will replace
the partials. The accumulator and the tail are those saved last time. -/
structure Valid (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (v : ℤ)
    (a : Request) (j : ℕ) : Prop where
  model : Refill.Model b t p (j+1) (frame b t p v (refining a) j) (refining a)
  small : (frame b t p v (refining a) j).sum < 2^352

theorem start (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (ht : f.total = ∑ i, (Refill.image t p i) ^ 2)
    (hr : a.row = rowBound (flatFin (rowX t))) (tie : f.answer a = none) :
    Valid 2 t p f.total a 0 := by
  refine ⟨Refill.Model.start gen hp ht hr (first_small tie) rfl rfl,?_⟩
  have lt := DecisionFirst.squares_lt gen hp ht
  have small : f.total.toNat < 2^112 := by omega
  change f.total.toNat*2^208 < 2^352
  calc f.total.toNat*2^208 < 2^112*2^208 := Nat.mul_lt_mul_of_pos_right small (by positivity)
    _ ≤ 2^352 := by norm_num

/-- The frame of round `j+1` carries the tile sums of its own dot launch. -/
theorem frame_eta (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (v : ℤ) (a : Request)
    (j : ℕ) :
    Refill.Data.mk (frame b t p v a j).sum (frame b t p v a j).tail (Refill.dotParts b t p (j+1)) =
      frame b t p v a j := by
  cases j <;> rfl

/-- The actual proposal pointer, workspace, memory and read-back word. -/
abbrev Continue := Buffer → Buffer → Mem → ℕ → Prop

def Compare (b w : ℕ) (t : Secret w) (p : Generated.Coordinates w) (v : ℤ) (a : Request) (j : ℕ)
    (src : Buffer) (M : Mem) (draw work : Buffer) (N : Mem) (prev : Buffer) (K : Mem)
    (post : Continue) :=
  ∀ (d : Site) (dot : List Alloc), Placement b w d dot a.row src M draw work N prev K →
    ∃ z, Result (Dot.machine b w d.draw d.work dot) z ∧
      (Refill.Carries b w d.key d.draw d.work z.mem
        (Refill.machine b w d.key d.draw d.work (j+1) d.heap).init →
      Refill.Launch b w d.key d.draw d.work (j+1) d.heap →
      let g := frame b t p v (refining a) j
      Maximum.Executes (Refill.machine b w d.key d.draw d.work (j+1) d.heap)
        (combined (Refill.updated b w d.draw d.work (j+1) (g.acc 11) g (refining a)) threadZero)
        (fun y => ∃ flag, d.draw.initialized y.mem 4 (drawStatus w) flag ∧
          post d.draw d.work y.mem flag))

theorem compare (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (image : Stored t p src M) (valid : Valid b t p f.total a j)
    (resume : Resumes b t p f.total a j draw work N)
    (digits : Digits.Represents b prev K (Refill.planes b t p (j+1)) bits)
    {post : Continue}
    (consume : ∀ (x y : Buffer) (Y : Mem),
      x.initialized Y 4 (drawStatus w) (status (answers b t p f a) (j+1)) →
      Valid b t p f.total a (j+1) →
      (answers b t p f a (j+1) = none → Resumes b t p f.total a (j+1) x y Y) →
      post x y Y (status (answers b t p f a) (j+1))) :
    Compare b w t p f.total a j src M draw work N prev K post := by
  intro d dot h
  have saved := resume _ _ _ _ h.flag h.coin h.sums h.bound
  obtain ⟨x,input,hx,ha⟩ :=
    Dot.received (base := b) h.width h.admit h.proposal h.target h.aligned h.apart image h.feed
      digits h.digits
  obtain ⟨z,done,-,-,next⟩ :=
    Refill.fromDot gen hp input hx ha h.distinct valid.model valid.small saved
  refine ⟨z,done,?_⟩
  intro carry launch
  obtain ⟨inp,mod,parts,-,-,-,-,later⟩ := next d.heap carry launch
  rw [frame_eta b t p f.total (refining a) j] at inp mod parts later
  obtain ⟨after,lt⟩ := later (frame b t p f.total (refining a) (j+1)) rfl rfl
  obtain ⟨eq,run⟩ := round gen hp mod inp rfl parts
  have same : Refill.outcome b (j+1) ((frame b t p f.total (refining a) j).acc 11)
      (frame b t p f.total (refining a) j) (refining a) = answers b t p f a (j+1) := eq
  rw [same] at run
  apply run.map
  intro y reply
  refine ⟨_,reply.1,consume d.draw d.work y.mem reply.1 ⟨after,lt⟩ ?_⟩
  intro tie key' draw' work' fresh
  exact refill_resume tie reply

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionLoop
