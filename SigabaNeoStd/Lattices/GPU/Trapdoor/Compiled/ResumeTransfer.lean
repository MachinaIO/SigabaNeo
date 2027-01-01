import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLoop
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff

/-!
# The saved words between a tie and the next dot launch

On a tie the draw carries status 5 and the workspace carries the coin,
accumulator and tail. The next dot launch receives exactly these bytes,
together with the row bound from the key. A new tape is never needed.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionLoop
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open DecisionFirst (Request statusOf Workspace)
open DecisionFirst.FP (code)
open WorkLayout (coinIndex sumIndex drawStatus)
open Compiled.Sum.Norm (rowIndex)

set_option exponentiation.threshold 1024

noncomputable section

variable {b w : ℕ} {t : Secret w} {p : Generated.Coordinates w}
variable {draw work key' draw' work' : Buffer}
variable {M N : Mem} {X Y : ℕ} {a : Request} {f : DecisionFirst.Data}

/-- The workspace does not mention the status of the request. -/
theorem workspace_refining (saved : Workspace b w work M X Y a) :
    Workspace b w work M X Y (refining a) :=
  ⟨saved.coins,saved.sum,saved.bound⟩

/-- A saved workspace copied word for word into the buffer of another launch. -/
theorem workspace_transfer (saved : Workspace b w work M X Y a)
    (tape : work.Feeds M work' N 8 3 (coinIndex b w) (coinIndex b w))
    (words : work.Feeds M work' N 4 19 (sumIndex b w) (sumIndex b w)) :
    Workspace b w work' N X Y a :=
  ⟨fun i hi => tape.read hi (saved.coins i hi),
    fun i hi => words.read (by omega) (saved.sum i hi),
    fun i hi => by
      have e := words.read (i := 11+i) (by omega)
        (by rw [← Nat.add_assoc]; exact saved.bound i hi)
      rwa [← Nat.add_assoc] at e⟩

/-- The saved words of a tie in the memory of a later launch. `M` holds the
status `refine` and a workspace. Its status word, three coin words and
nineteen accumulator and tail words reach `N` at the same indices of the
buffers `draw'` and `work'`, and `N` holds the row bound in `key'`. -/
theorem resume_transfer (status : draw.initialized M 4 (drawStatus w) 5)
    (saved : Workspace b w work M X Y a)
    (word : draw.Feeds M draw' N 4 1 (drawStatus w) (drawStatus w))
    (tape : work.Feeds M work' N 8 3 (coinIndex b w) (coinIndex b w))
    (words : work.Feeds M work' N 4 19 (sumIndex b w) (sumIndex b w))
    (row : key'.initialized N 8 (rowIndex w) a.row) :
    Refill.Resume b w key' draw' work' N X Y (refining a) :=
  ⟨word.read (i := 0) Nat.one_pos status,row,
    workspace_refining (workspace_transfer saved tape words)⟩

/-! ## The frame after a tie -/

/-- An undecided `decision_first` leaves the status `refine` and the saved
words of the frame of round one. -/
theorem first_frame (tie : f.answer b a = none)
    (status : draw.initialized M 4 (drawStatus w) (statusOf (code (f.answer b a))))
    (saved : f.answer b a = none → Workspace b w work M (DecisionFirst.scaled b (f.total b)) (f.tail b a) a) :
    draw.initialized M 4 (drawStatus w) 5 ∧
    Workspace b w work M (frame b t p (f.total b) (refining a) 0).sum
      (frame b t p (f.total b) (refining a) 0).tail (refining a) := by
  rw [tie] at status
  exact ⟨status,workspace_refining (saved tie)⟩

/-- An undecided `decision_refill` of round `j+1` leaves the status `refine`
and the saved words of the frame of round `j+2`. -/
theorem refill_frame {v : ℤ} {j : ℕ} {o : Option Bool} {m : Mem} (tie : o = none)
    (reply : Refill.Reply b w draw work (j+1) a ((frame b t p v a j).acc 11)
      (Refill.span (frame b t p v a j) a) o m M) :
    draw.initialized M 4 (drawStatus w) 5 ∧
    Workspace b w work M (frame b t p v a (j+1)).sum (frame b t p v a (j+1)).tail a := by
  subst tie
  exact ⟨reply.1,reply.2.1 rfl⟩

/-! ## The saved words of the next dot launch -/

/-- The initial frame from the memory left by `decision_first`. -/
theorem first_resume (tie : f.answer b a = none)
    (status : draw.initialized M 4 (drawStatus w) (statusOf (code (f.answer b a))))
    (saved : f.answer b a = none → Workspace b w work M (DecisionFirst.scaled b (f.total b)) (f.tail b a) a)
    (word : draw.Feeds M draw' N 4 1 (drawStatus w) (drawStatus w))
    (tape : work.Feeds M work' N 8 3 (coinIndex b w) (coinIndex b w))
    (words : work.Feeds M work' N 4 19 (sumIndex b w) (sumIndex b w))
    (row : key'.initialized N 8 (rowIndex w) a.row) :
    Refill.Resume b w key' draw' work' N (frame b t p (f.total b) (refining a) 0).sum
      (frame b t p (f.total b) (refining a) 0).tail (refining a) :=
  resume_transfer (first_frame (t := t) (p := p) tie status saved).1 (saved tie) word tape words
    row

/-- The next frame from the memory left by the refill launch
of round `j+1`. -/
theorem refill_resume {v : ℤ} {j : ℕ} {o : Option Bool} {m : Mem} (tie : o = none)
    (reply : Refill.Reply b w draw work (j+1) (refining a)
      ((frame b t p v (refining a) j).acc 11)
      (Refill.span (frame b t p v (refining a) j) (refining a)) o m M)
    (word : draw.Feeds M draw' N 4 1 (drawStatus w) (drawStatus w))
    (tape : work.Feeds M work' N 8 3 (coinIndex b w) (coinIndex b w))
    (words : work.Feeds M work' N 4 19 (sumIndex b w) (sumIndex b w))
    (row : key'.initialized N 8 (rowIndex w) a.row) :
    Refill.Resume b w key' draw' work' N (frame b t p v (refining a) (j+1)).sum
      (frame b t p v (refining a) (j+1)).tail (refining a) :=
  have h := refill_frame tie reply
  resume_transfer (a := refining a) h.1 h.2 word tape words row

/-- The physical copy that turns the memory `M` left by a tie into the saved
words of the frame of round `j+1` in any later memory. -/
def Resumes (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (v : ℤ) (a : Request) (j : ℕ)
    (draw work : Buffer) (M : Mem) : Prop :=
  ∀ (key' draw' work' : Buffer) (N : Mem),
    draw.Feeds M draw' N 4 1 (drawStatus w) (drawStatus w) →
    work.Feeds M work' N 8 3 (coinIndex b w) (coinIndex b w) →
    work.Feeds M work' N 4 19 (sumIndex b w) (sumIndex b w) →
    key'.initialized N 8 (rowIndex w) a.row →
    Refill.Resume b w key' draw' work' N (frame b t p v (refining a) j).sum
      (frame b t p v (refining a) j).tail (refining a)

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionLoop
