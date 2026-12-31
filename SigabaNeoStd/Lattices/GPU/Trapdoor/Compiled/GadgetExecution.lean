import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDescent
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetImage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetResult
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBegin

/-!
# The decoded online sampler from launch to return
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine coeff lane)
open Octet (region Complete)
open SigabaNeo.Lattices.Trapdoor.MP12 (ZV)

variable {p : Params} {f : Tape} {a : Values} {k : ℕ} {N : Mem}

/-- On exit, every column has been written, including the zero digit
correction of a failed column. The separate status word is the maximum
of all lane contributions. -/
def Result (p : Params) (a : Values) (f : Tape) (z : State (Id p)) : Prop :=
  (Status.status p).Has z.mem (a.cap f) ∧
  ∀ k < Entry.degree, Published p a k ((a.column f k).getD 0) z.mem

private theorem finish (j : Job p k) (h : Ready p f a) {M : Mem} (inputs : Inputs p M)
    (out : Published p a k ((a.column f k).getD 0) j.image)
    (cap : j.cap = a.cap f) (res : j.result = a.report f)
    (stored : Column.Stored j M (a.column f k)) :
    Complete j.goal M (fun t s =>
      Abs s 5019 (Context.complete t (a.invalid k) (if (a.column f k).isNone then 1 else 0))) := by
  refine Job.publish (o := a.column f k) h.toSetup inputs out
    (fun z hz i => (stored z hz i).1) (fun z hz i => (stored z hz i).2) ?_ ?_ ?_
  · intro t ht
    by_cases lead : lane t = 0 <;> simp [res,Values.report,ht,Values.code,lead]
  · intro t _
    rw [res,cap]
    exact a.limit f h.blocks t
  · intro good
    by_cases e : a.target k < Entry.modulus
    · exact ite_eq_left e
    simp [Values.column,e] at good

private theorem start (h : Ready p f a) (j : Job p k)
    (out : Published p a k ((a.column f k).getD 0) j.image)
    (cap : j.cap = a.cap f) (res : j.result = a.report f) :
    Complete j.goal (machine p).init (fun t s => s = ((machine p).env t).start) := by
  have init : Inputs p (machine p).init := fun _ _ => rfl
  have bad (e : a.column f k = none) := finish j h init out cap res
    (by rw [e]; rintro _ eq; contradiction)
  by_cases tgt : a.target k < Entry.modulus
  · by_cases ok : a.status = 0
    · refine j.valid h.toSetup tgt ok ?_
      have tr : Column.Trace (Column.words f k) (a.diff k) (a.column f k) := by
        rw [Values.column,ite_eq_left ⟨tgt,ok⟩]
        exact Column.trace _ _
      refine tr.execute h.toSetup init ?_
      intro M hm saved
      have run := finish j h hm out cap res saved
      rw [Values.invalid,ite_eq_left tgt] at run
      exact run
    · refine j.failed h.toSetup tgt ok ?_
      have e : a.column f k = none := ite_eq_right (fun g => ok g.2)
      have fail := bad e
      rw [e,Values.invalid,ite_eq_left tgt] at fail
      exact fail
  · refine j.invalid h.toSetup tgt ?_
    have e : a.column f k = none := ite_eq_right (fun g => tgt g.1)
    have fail := bad e
    rw [e,Values.invalid,ite_eq_right tgt] at fail
    exact fail

theorem execute (h : Ready p f a) :
    ∃ W : WriteSet, (∀ l, W l → writable p l) ∧
      Maximum.Executes (machine p) W (Result p a f) := by
  obtain ⟨image,bytes⟩ := image h.separate a (fun k => (a.column f k).getD 0)
  have inside (i : ℕ) (hi : i < Entry.degree) : i < 8*p.blocks := by
    rw [h.blocks]
    exact hi
  obtain ⟨W,wr,run⟩ := grid h.blocks h.separate h.zero (a.cap f) (a.report f)
    (a.maximum f h.blocks) image (fun i => by
      let j : Job p i.val := ⟨inside _ i.isLt,i.isLt,h.separate,image,a.cap f,a.report f⟩
      have run := start h j (bytes _ i.isLt) rfl rfl
      obtain ⟨W,N,sub,out,_,exec⟩ := run.run (fun t => ((machine p).env t).start)
        (fun _ _ => rfl)
      exact ⟨W,N,sub,out,exec⟩)
  exact ⟨W,wr,run.map fun _ z =>
    ⟨z.1,fun i hi => (bytes i hi).read (inside i hi) z.2⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
