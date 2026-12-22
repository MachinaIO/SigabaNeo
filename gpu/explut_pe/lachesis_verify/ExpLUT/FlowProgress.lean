import ExpLUT.FlowIssue

/-! Local progress of the real sparse replayer under the exact memory preconditions. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

/-- At a live line, the only outstanding preconditions for issue are
    occupied addresses and bytes initialized before being read. -/
def Resolved (e : E) (init : Init) (m : Bytes) (s : S) : Line → Prop
  | .ld sp k ds a => ∀ n, s.val e a = some n →
      ∃ ls, e.elems sp k ds.length n = some ls ∧ Backed init m ls
  | .st sp k a xs => ∀ n, s.val e a = some n →
      ∃ ls, e.elems sp k xs.length n = some ls
  | _ => True

variable {p : Plan} {e : E} {init : Init} {m : Bytes} {f : Replay.Frame} {l : Line}

theorem progress (h : Ready e (f.view e) l) (hm : Resolved e init m (f.view e) l) :
    ∃ out f' m', Emits e init m f l out f' m' := by
  cases l with
  | stop => exact ⟨_,_,_,emit_exit ..⟩
  | jump g j =>
    obtain ⟨_,hg⟩ := h
    exact ⟨_,_,_,emit_jump j hg⟩
  | alu op d xs =>
    obtain ⟨_,hv,len,hu⟩ := h
    exact ⟨_,_,_,emit_alu d hv len hu⟩
  | ld sp k ds a =>
    obtain ⟨_,ha⟩ := h
    obtain ⟨_,hs,hb⟩ := hm _ ha
    obtain ⟨_,_,_,hout⟩ := emit_load ha hs hb
    exact ⟨_,_,_,hout⟩
  | st sp k a xs =>
    obtain ⟨⟨_,ha⟩,_,hv⟩ := h
    obtain ⟨_,hs⟩ := hm _ ha
    exact ⟨_,_,_,emit_store ha hs hv⟩

theorem reached_progress {d : KDecoded} {rs : Facts} {rounds : Nat}
    (h : verified d rs rounds) (launch : KLaunch) (c t : Nat)
    (r : Reached (launch.env d c t) (f.view (launch.env d c t)))
    (hm : ∀ op : Line, d.body[f.pc]? = some op.ptx →
      Resolved (launch.env d c t) init m (f.view (launch.env d c t)) op) :
    ∃ op : Line, d.body[f.pc]? = some op.ptx ∧ ∃ out f' m',
      Emits (launch.env d c t) init m f op out f' m' ∧
      Valid (launch.env d c t) (f.view (launch.env d c t)) out (f'.view (launch.env d c t)) := by
  obtain ⟨_,op,hget,hr⟩ := verified_registers h launch c t _ r
  obtain ⟨o,f',m',hs⟩ := progress hr (hm op hget)
  exact ⟨op,hget,o,f',m',hs,hs.valid hget⟩

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.progress
#print axioms Flow.reached_progress
end ExpLUT
