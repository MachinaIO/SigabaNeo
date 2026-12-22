import ExpLUT.FlowRead

/-! Progress with precise events, successor registers and bytes in the concrete checker. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

/-- One concrete, byte-published step, including the exact successor frame. -/
def Emits (e : E) (init : Init) (m : Bytes) (f : Replay.Frame) (l : Line)
    (out : StepOut Loc) (f' : Replay.Frame) (m' : Bytes) : Prop :=
  (∃ q, Replay.issue e init m f l.ptx.1 l.ptx.2 = some q ∧ q.out = out ∧ q.next = f') ∧
    publish init m out = some m'

variable {e : E} {init : Init} {m : Bytes} {f : Replay.Frame}

theorem emit_exit (e : E) (init : Init) (m : Bytes) (f : Replay.Frame) :
    Emits e init m f .stop done {f with pc := e.code.length} m := by
  exact ⟨⟨_,rfl,rfl,rfl⟩,rfl⟩

theorem emit_jump {g : Guard Reg} {b : Bool} (j : Nat)
    (h : g.eval e (f.view e) = some b) :
    Emits e init m f (.jump g j) quiet (if b then {f with pc := j} else f.adv) m := by
  refine ⟨?_,rfl⟩
  simp only [Line.ptx,Replay.issue]
  split
  · grind
  next value he =>
    obtain rfl : value = b := Option.some.inj (he.symm.trans h)
    exact ⟨_,rfl,rfl,rfl⟩

theorem emit_alu {op : AluOp} {xs : List (Src Reg)} {vs : List Nat} (d : Reg)
    (hv : xs.mapM ((f.view e).val e) = some vs)
    (len : xs.length = op.arity) (total : op.unspec vs = none) :
    Emits e init m f (.alu op d xs) quiet (f.set d (op.apply vs)).adv m := by
  refine ⟨?_,rfl⟩
  simp only [Line.ptx,Replay.issue]
  split
  · grind
  next us he =>
    obtain rfl : us = vs := Option.some.inj (he.symm.trans hv)
    split
    · exact ⟨_,rfl,rfl,rfl⟩
    · grind

theorem emit_store {sp : Win} {k n : Nat} {a : Src Reg} {xs : List (Src Reg)}
    {ls : List Word} {vs : List Nat}
    (ha : (f.view e).val e a = some n) (hs : e.elems sp k xs.length n = some ls)
    (hv : xs.mapM ((f.view e).val e) = some vs) :
    Emits e init m f (.st sp k a xs) (putLog k ls vs) f.adv (push m ls vs k) := by
  refine ⟨?_,publish_store ..⟩
  simp only [Line.ptx,Replay.issue]
  split
  · grind
  next addr he =>
    obtain rfl : addr = n := Option.some.inj (he.symm.trans ha)
    split
    next loc vals hl hv' =>
      obtain rfl : loc = ls := Option.some.inj (hl.symm.trans hs)
      obtain rfl : vals = vs := Option.some.inj (hv'.symm.trans hv)
      exact ⟨_,rfl,rfl,rfl⟩
    · grind

theorem emit_load {sp : Win} {k n : Nat} {a : Src Reg} {ds : List Reg} {ls : List Word}
    (ha : (f.view e).val e a = some n) (hs : e.elems sp k ds.length n = some ls)
    (hb : Backed init m ls) :
    ∃ cs : Reads, ls.mapM (pull init m) = some cs ∧ cs.length = ds.length ∧
      Emits e init m f (.ld sp k ds a) (readLog ls cs) (f.load (ds.zip cs)).adv m := by
  obtain ⟨len,width⟩ := elem_shape hs
  obtain ⟨cs,hc,hn,ho⟩ := hb.pull len width
  refine ⟨cs,hc,ho.1,?_,publish_load hc⟩
  simp only [Line.ptx,Replay.issue]
  split
  · grind
  next addr he =>
    obtain rfl : addr = n := Option.some.inj (he.symm.trans ha)
    split
    · grind
    next loc hl =>
      obtain rfl : loc = ls := Option.some.inj (hl.symm.trans hs)
      change loc.mapM (fun l => do
        let x ← readLE init m l
        return (Val.num x,x)) = some cs at hc
      rw [hc]
      simp only [Option.bind_eq_bind,Option.bind_some]
      split <;> exact ⟨_,rfl,rfl,rfl⟩

theorem Emits.valid {l : Line} {out : StepOut Loc} {f' : Replay.Frame} {m' : Bytes}
    (h : Emits e init m f l out f' m') (code : e.code[f.pc]? = some l.ptx) :
    Valid e (f.view e) out (f'.view e) := by
  obtain ⟨⟨q,_,rfl,rfl⟩,_⟩ := h
  unfold Valid
  rw [show (f.view e).pc = f.pc from rfl,code]
  exact q.legal

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.emit_exit
#print axioms Flow.emit_jump
#print axioms Flow.emit_alu
#print axioms Flow.emit_store
#print axioms Flow.emit_load
#print axioms Flow.Emits.valid
end ExpLUT
