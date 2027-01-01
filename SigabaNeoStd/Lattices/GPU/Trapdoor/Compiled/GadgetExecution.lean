import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetColumn
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetImage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetResult
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLaunch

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
def Result (p : Params) (cfg : Config p) (a : Values) (f : Tape) (z : State (Id p)) : Prop :=
  (Status.status p).Has z.mem (a.cap cfg f) ∧
  ∀ k < Entry.degree, Published p a k ((a.column cfg f k).getD 0) z.mem

private theorem finish (cfg : Config p) (j : Job p k) (h : Ready p f a) {M : Mem} (inputs : Inputs p M)
    (out : Published p a k ((a.column cfg f k).getD 0) j.image)
    (cap : j.cap = a.cap cfg f) (res : j.result = a.report cfg f)
    (stored : Column.Stored j M (a.column cfg f k)) :
    Complete j.goal M (fun t s =>
      Abs s 30 (Context.complete t (a.invalid k) (if (a.column cfg f k).isNone then 1 else 0))) := by
  refine Job.publish (o := a.column cfg f k) h.toSetup inputs out
    (fun z hz i => (stored z hz i).1) (fun z hz i => (stored z hz i).2) ?_ ?_ ?_
  · intro t ht
    by_cases lead : lane t = 0 <;> simp [res,Values.report,ht,Values.code,lead]
  · intro t _
    rw [res,cap]
    exact a.limit cfg f h.blocks t
  · intro good
    by_cases e : a.target k < Entry.modulus
    · exact ite_eq_left e
    simp [Values.column,e] at good

private theorem start (cfg : Config p) (h : Ready p f a) (j : Job p k)
    (out : Published p a k ((a.column cfg f k).getD 0) j.image)
    (cap : j.cap = a.cap cfg f) (res : j.result = a.report cfg f) :
    Complete j.goal (machine p).init (fun t s => s = ((machine p).env t).start) := by
  have init : Inputs p (machine p).init := fun _ _ => rfl
  have bad (e : a.column cfg f k = none) := finish cfg j h init out cap res
    (by rw [e]; rintro _ eq; contradiction)
  by_cases tgt : a.target k < Entry.modulus
  · by_cases ok : a.status = 0
    · refine j.valid cfg h.toSetup tgt ok ?_
      have tr := RadixTrace.column_run cfg.prefixRadix (RadixTrace.words p.base p.width f k)
        (Read.stop p) (extraCount p.base p.width) (a.diff k)
      refine Column.execute (j := j) cfg tr h.toSetup init ?_
      intro M hm saved
      have e : a.column cfg f k =
          ((RadixTrace.cursor (RadixTrace.words p.base p.width f k) (Read.stop p) 0).run
            (Geometric.columnScript cfg.prefixRadix (extraCount p.base p.width) (a.diff k))).map
              (RadixTrace.digits (count cfg)) := ite_eq_left ⟨tgt,ok⟩
      have run := finish cfg j h hm out cap res (by rw [e]; exact saved)
      rw [Values.invalid,ite_eq_left tgt,e] at run
      exact run
    · refine j.failed h.toSetup tgt ok ?_
      have e : a.column cfg f k = none := ite_eq_right (fun g => ok g.2)
      have fail := bad e
      rw [e,Values.invalid,ite_eq_left tgt] at fail
      exact fail
  · refine j.invalid h.toSetup tgt ?_
    have e : a.column cfg f k = none := ite_eq_right (fun g => tgt g.1)
    have fail := bad e
    rw [e,Values.invalid,ite_eq_right tgt] at fail
    exact fail

theorem execute (cfg : Config p) (h : Ready p f a) :
    ∃ W : WriteSet, (∀ l, W l → writable p l) ∧
      Maximum.Executes (machine p) W (Result p cfg a f) := by
  obtain ⟨image,bytes⟩ := image h.separate a (fun k => (a.column cfg f k).getD 0)
  have inside (i : ℕ) (hi : i < Entry.degree) : i < 8*p.blocks := by
    rw [h.blocks]
    exact hi
  obtain ⟨W,wr,run⟩ := grid h.blocks h.separate h.zero (a.cap cfg f) (a.report cfg f)
    (a.maximum cfg f h.blocks) image (fun i => by
      let j : Job p i.val := ⟨inside _ i.isLt,i.isLt,h.separate,image,a.cap cfg f,a.report cfg f⟩
      have run := start cfg h j (bytes _ i.isLt) rfl rfl
      obtain ⟨W,N,sub,out,_,exec⟩ := run.run (fun t => ((machine p).env t).start)
        (fun _ _ => rfl)
      exact ⟨W,N,sub,out,exec⟩)
  exact ⟨W,wr,run.map fun _ z =>
    ⟨z.1,fun i hi => (bytes i hi).read (inside i hi) z.2⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
