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
open DecisionFirst (Request statusOf combined threadZero drawStatus rowIndex)
open DecisionFirst.Save (coinIndex sumIndex)

set_option exponentiation.threshold 1024

noncomputable section

variable {pub : Public 31} {t : Secret 31} {p : Generated.Coordinates 31}
  {a : Request} {f : DecisionFirst.Data} {j : ℕ} {v : ℤ}
  {src prev draw work : Buffer} {M K N : Mem} {bits : BitVec (264*(31*1024))}

/-- The host can hand the final status and its actual storage to the next launch. -/
abbrev Post := Buffer → Mem → ℕ → Prop

def Notified (post : Post) (flag : ℕ) :=
  ∀ (b : Buffer) (Y : Mem), b.initialized Y 4 drawStatus flag → post b Y flag

/-- The first counter is the number of refinements left. The second
counter is the number already performed. -/
def Chain (t : Secret 31) (p : Generated.Coordinates 31) (v : ℤ) (a : Request)
    (src : Buffer) (M : Mem) (post : Post) :
    ℕ → ℕ → Buffer → Buffer → Mem → Buffer → Mem → Prop
  | 0, _, draw, _, N, _, _ => post draw N 5
  | n+1, j, draw, work, N, prev, K =>
      RefineProduct.Forward t prev K fun next Y =>
        Compare t p v a j src M draw work N next Y fun b w Z flag =>
          if flag = 5 then Chain t p v a src M post n (j+1) b w Z next Y
          else post b Z flag

theorem chain (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (image : Stored t p src M) {post : Post} (n : ℕ) (limit : j+n = 224)
    (tie : answers t p f a j = none) (valid : Valid t p f.total a j)
    (resume : Resumes t p f.total a j draw work N)
    (planes : Digits.Represents prev K (Refill.planes 2 t p j) bits)
    (notify : Notified post (poll (status (answers t p f a)) j n)) :
    Chain t p f.total a src M post n j draw work N prev K := by
  induction n generalizing j draw work N prev K bits with
  | zero =>
    rw [Nat.add_zero] at limit
    subst j
    exact (answers_last tie).elim
  | succ n ih =>
    have current : status (answers t p f a) j = 5 := (status_refine _).mpr tie
    rw [poll,ite_eq_left current] at notify
    rw [Chain]
    apply RefineProduct.round gen hp planes
    intro next Y digits rep
    apply compare gen hp image valid resume rep
    intro b w Z written nextValid saved
    split
    · rename_i again
      have nextTie := (status_refine _).mp again
      exact ih (by omega) nextTie nextValid (saved nextTie) rep notify
    · rename_i stop
      rw [poll_stop n stop] at notify
      exact notify _ _ written

/-- One initialization on the stored image before the first refinement. -/
def Begin (t : Secret 31) (p : Generated.Coordinates 31) (v : ℤ) (a : Request)
    (src : Buffer) (M : Mem) (draw work : Buffer) (N : Mem) (post : Post) :=
  ∀ (x y : Buffer) (heap : List Alloc),
    (Digits.Init.launch x y heap).Admits init_digits_kernel →
    x.Fits heap (16*(85760+31744)) → y.Fits heap (4*698368) →
    x.addr % 16 = 0 → x.slot ≠ y.slot →
    src.Feeds M x (Digits.Init.machine x y heap).init 8 (2*31744) (2*85760) (2*85760) →
    ∃ z, Result (Digits.Init.machine x y heap) z ∧
      Chain t p v a src M post 224 0 draw work N y z.mem

/-- The status from the first grid determines whether to initialize.
The failure path of white also executes this first grid. -/
def Runs (t : Secret 31) (p : Generated.Coordinates 31) (v : ℤ) (a : Request)
    (src : Buffer) (M : Mem) (key draw work coins : Buffer) (heap : List Alloc) (post : Post) :=
  ∃ z, Result (DecisionFirst.machine key draw work coins heap) z ∧
    ∃ flag, draw.initialized z.mem 4 drawStatus flag ∧
      if flag = 5 then Begin t p v a src M draw work z.mem post else post draw z.mem flag

theorem live (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (image : Stored t p src M) {key coins : Buffer} {heap : List Alloc}
    (h : DecisionFirst.Prepared key draw work coins heap f a) (ok : a.status = 0)
    (ht : f.total = ∑ i, (Refill.image t p i) ^ 2)
    (hr : a.row = rowBound (flatFin (rowX t))) {post : Post}
    (notify : Notified post (poll (status (answers t p f a)) 0 224)) :
    Runs t p f.total a src M key draw work coins heap post := by
  obtain ⟨d,dec,z,done,word,saved,-⟩ := first gen hp h ok ht
  rw [decision_first_ptx_decoded,Option.some.injEq] at dec
  subst d
  refine ⟨z,done,status (answers t p f a) 0,word,?_⟩
  split
  · rename_i refineNow
    have tie : f.answer a = none := (status_refine _).mp refineNow
    intro x y heap' admit source target aligned apart feed
    obtain ⟨k,decoded,r,init,rep⟩ :=
      Digits.Init.step gen hp admit source target aligned apart image feed
    rw [init_digits_ptx_decoded,Option.some.injEq] at decoded
    subst k
    have resume : Resumes t p f.total a 0 draw work z.mem := fun _ _ _ _ =>
      first_resume tie word saved
    exact ⟨r,init,chain gen hp image 224 rfl tie (start gen hp ht hr tie) resume rep notify⟩
  · rename_i stop
    rw [poll_stop 224 stop] at notify
    exact notify _ _ word

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionLoop
