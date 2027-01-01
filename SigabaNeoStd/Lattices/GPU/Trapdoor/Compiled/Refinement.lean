import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillArrival
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefineProduct

/-!
# The refinement loop over the actual status and digit buffers

Only the first tie initializes the planes. Every later tie reuses the
planes left by the preceding advance grid. In each case the comparison
reads the coin and the accumulators saved by the preceding decision.
The caller supplies the prepared key, placements and byte continuity,
including that of the signed image left by the proposal norm launch.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionLoop
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open DecisionFirst (Request statusOf combined threadZero)
open WorkLayout (pitch imageIndex drawStatus)

set_option exponentiation.threshold 1024

noncomputable section

variable {b w : ℕ} {pub : Public w} {t : Secret w} {p : Generated.Coordinates w}
  {a : Request} {f : DecisionFirst.Data} {j : ℕ} {v : ℤ}
  {src prev draw work : Buffer} {M K N : Mem} {bits : BitVec (264*(w*1024))}

/-- The host can hand the final status and its actual storage to the next launch. -/
abbrev Post := Buffer → Mem → ℕ → Prop

/-- Any buffer holding the status word, for a proposal of width `w`. -/
def Notified (w : ℕ) (post : Post) (flag : ℕ) :=
  ∀ (x : Buffer) (Y : Mem), x.initialized Y 4 (drawStatus w) flag → post x Y flag

/-- The first counter is the number of refinements left. The second
counter is the number already performed. -/
def Chain (b w : ℕ) (t : Secret w) (p : Generated.Coordinates w) (v : ℤ) (a : Request)
    (src : Buffer) (M : Mem) (post : Post) :
    ℕ → ℕ → Buffer → Buffer → Mem → Buffer → Mem → Prop
  | 0, _, draw, _, N, _, _ => post draw N 5
  | n+1, j, draw, work, N, prev, K =>
      RefineProduct.Forward b t prev K fun next Y =>
        Compare b w t p v a j src M draw work N next Y fun x y Z flag =>
          if flag = 5 then Chain b w t p v a src M post n (j+1) x y Z next Y
          else post x Z flag

theorem chain (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (image : Stored t p src M) {post : Post} (n : ℕ) (limit : j+n = 224)
    (tie : answers b t p f a j = none) (valid : Valid b t p (f.total b) a j)
    (resume : Resumes b t p (f.total b) a j draw work N)
    (planes : Digits.Represents b prev K (Refill.planes b t p j) bits)
    (notify : Notified w post (poll (status (answers b t p f a)) j n)) :
    Chain b w t p (f.total b) a src M post n j draw work N prev K := by
  induction n generalizing j draw work N prev K bits with
  | zero =>
    rw [Nat.add_zero] at limit
    subst j
    exact (answers_last tie).elim
  | succ n ih =>
    have current : status (answers b t p f a) j = 5 := (status_refine _).mpr tie
    rw [poll,ite_eq_left current] at notify
    rw [Chain]
    apply RefineProduct.round gen hp planes
    intro next Y digits rep
    apply compare gen hp image valid resume rep
    intro x y Z written nextValid saved
    split
    · rename_i again
      have nextTie := (status_refine _).mp again
      exact ih (by omega) nextTie nextValid (saved nextTie) rep notify
    · rename_i stop
      rw [poll_stop n stop] at notify
      exact notify _ _ written

/-- One initialization on the stored image before the first refinement. -/
def Begin (b w : ℕ) (t : Secret w) (p : Generated.Coordinates w) (v : ℤ) (a : Request)
    (src : Buffer) (M : Mem) (draw work : Buffer) (N : Mem) (post : Post) :=
  ∀ (x y : Buffer) (heap : List Alloc),
    (Digits.Init.launch w x y heap).Admits (Digits.Init.kernel b w) →
    x.Fits heap (16*(imageIndex w+w*1024)) → y.Fits heap (4*(2*pitch b w)) →
    x.addr % 16 = 0 → x.slot ≠ y.slot →
    src.Feeds M x (Digits.Init.machine b w x y heap).init 8 (2*(w*1024)) (2*imageIndex w)
      (2*imageIndex w) →
    ∃ z, Result (Digits.Init.machine b w x y heap) z ∧
      Chain b w t p v a src M post 224 0 draw work N y z.mem

/-- The status from the first grid determines whether to initialize.
The failure path of white also executes this first grid. -/
def Runs (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (v : ℤ) (a : Request)
    (src : Buffer) (M : Mem) (key draw work coins : Buffer) (heap : List Alloc) (post : Post) :=
  ∃ z, Result (DecisionFirst.machine b w key draw work coins heap) z ∧
    ∃ flag, draw.initialized z.mem 4 (drawStatus w) flag ∧
      if flag = 5 then Begin b w t p v a src M draw work z.mem post else post draw z.mem flag

theorem live
    {src draw work : Buffer} {M : Mem} (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
    (image : Stored t p src M) {key coins : Buffer} {heap : List Alloc}
    (h : DecisionFirst.Prepared b w key draw work coins heap f a) (ok : a.status = 0)
    (ht : (f.total b) = ∑ i, (Refill.image t p i) ^ 2)
    (hr : a.row = rowBound (flatFin (rowX t))) {post : Post}
    (notify : Notified w post (poll (status (answers b t p f a)) 0 224)) :
    Runs b t p (f.total b) a src M key draw work coins heap post := by
  obtain ⟨z,done,word,saved,-⟩ := first gen hp h ok ht
  refine ⟨z,done,status (answers b t p f a) 0,word,?_⟩
  split
  · rename_i refineNow
    have tie : f.answer b a = none := (status_refine _).mp refineNow
    intro x y heap' admit source target aligned apart feed
    obtain ⟨r,init,rep⟩ :=
      Digits.Init.step gen hp admit source target aligned apart image feed
    have resume : Resumes b t p (f.total b) a 0 draw work z.mem := fun _ _ _ _ =>
      first_resume tie word saved
    exact ⟨r,init,chain gen hp image 224 rfl tie (start gen hp ht hr tie) resume rep notify⟩
  · rename_i stop
    rw [poll_stop 224 stop] at notify
    exact notify _ _ word

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionLoop
