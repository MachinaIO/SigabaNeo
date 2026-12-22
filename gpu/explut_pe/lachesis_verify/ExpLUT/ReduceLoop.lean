import ExpLUT.ReducePrepare
import ExpLUT.ProjectLoop

/-! The accumulator handed to each projection is exactly the pointwise sum computed by the preceding iteration. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


def rounds4 (a : Nat → Column) (k : Nat) : Nat → List Access
  | 0 => (a k).events ++ (a k).work.next.trace
  | n+1 => (a k).events ++ rounds4 a (k+1) n

structure Sequence (a : Nat → Column) : Prop where
  valid : ∀ k < 24, (a k).Valid
  index : ∀ k < 24, (a k).k=k
  next : ∀ k < 23, (a (k+1)).toLane = (a k).work.next

variable {p q : Column} {s t : S}

private theorem transfer (ok : p.Good) (same : q.toLane=p.work.next) (inc : q.k=p.k+1)
    (endState : p.work.End s) (out : p.work.next.Start t)
    (cnt : t.regs (MulStage.kreg p.work.L) = some (p.work.k+1))
    (keep : ∀ z : Nat, z<112 → z ≠ MulStage.kreg p.work.L → t.regs z=s.regs z) :
    q.Initial t := by
  have h4 : p.work.L=4 := ok.shape
  rw [h4] at keep cnt
  have copy (z : Nat) (hz : z<112) := keep z hz (by change z ≠ 112; omega)
  have side := endState.1.2.2.2.2.2 rfl
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  · change q.toLane.Base t
    rw [same]; exact out.1
  · exact (copy _ (by decide)).trans endState.1.2.1
  · change t.regs (MulStage.dcCopy q.L).dest = some (depot+MulStage.fwdBase q.L)
    rw [same,show p.work.next.L = 4 from h4]
    have d := endState.1.2.2.1
    rw [h4] at d
    exact (copy _ (by decide)).trans d
  · change q.L=7 → _
    rw [same,show p.work.next.L = 4 from h4]; simp
  · change t.regs (MulStage.kreg q.L) = some q.k
    rw [same,show p.work.next.L = 4 from h4,inc]; exact cnt
  · intro _
    change t.regs 7 = some q.ct ∧ t.regs 36 = some q.ct ∧ t.regs 37 = some q.pk ∧
      t.regs 108 = some (((q.pkg*24+q.col)*12+q.digit)*2)
    rw [same,copy 7 (by decide),copy 36 (by decide),copy 37 (by decide),copy 108 (by decide)]
    exact side
  · change q.L=4 → ∀ i : Nat, i < 64 → t.regs (42+i) = some (q.input i)
    rw [same]; exact out.2
  · rw [same,copy 111 (by decide)]; exact endState.2.1 h4

end Projection
open Projection

theorem reduction_loop {a : Nat → Column} {s : S} {e : E} {k n : Nat}
    (ok : Sequence a) (tg : Projection.Targets e.code) (len : k+n=23)
    (st : (a k).Initial s) :
    Cert e (fun _ => False) s (e.code.drop 115) (rounds4 a k n) := by
  induction n generalizing k s with
  | zero =>
    have valid := ok.valid k (by omega)
    rw [rounds4,Column.events,List.append_assoc,List.append_assoc]
    exact reduction_prepare valid tg st (fun _ h =>
      projection_final valid.1 ((ok.index k (by omega)).trans (by omega)) tg.col tg.stage tg.tail h)
  | succ n ih =>
    have valid := ok.valid k (by omega)
    have sh : (a k).work.L=4 := valid.1.shape
    have good := projection_good valid.1
    rw [rounds4,Column.events,List.append_assoc,List.append_assoc]
    apply reduction_prepare valid tg st
    intro t start
    apply projection_loop valid.1 tg.col start
    intro u ready
    have stage : MulStage.Targets (a k).work.L e.code := by rw [sh]; exact tg.stage
    rw [← sh,← stage.begin]
    apply stage_update good stage ready
    intro v last
    have ind := ok.index k (by omega)
    refine stage_branch good last ?_ (fun _ h => by
      rw [sh] at h; change (a k).k+1=24 at h; omega)
    intro w _ out cnt keep
    rw [sh]
    exact ih (by omega) (Projection.transfer valid.1 (ok.next k (by omega))
      (by rw [ok.index (k+1) (by omega),ind]) last out cnt keep)

#print axioms reduction_loop
end ExpLUT
