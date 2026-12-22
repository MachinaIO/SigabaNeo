import ExpLUT.FlowControl

/-! All vector accesses and scalar launch-parameter loads retain their exact records in the checked step. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

variable {g : Graph} {p : Contract} {r : Runner g p}
    {x : File} {w fuel : Nat} {f : Replay.Frame} {m : Bytes}

theorem Pending.read {sp : Win} {k : Nat} {ds : List Reg} {src : Src Reg}
    (a : Pending r x w f.pc fuel) (s : Situated r x w f m)
    (code : r.e.code[f.pc]? = some (Line.ld sp k ds src).ptx)
    (ready : Ready r.e (f.view r.e) (.ld sp k ds src))
    (ok : g.line f.pc (.ld sp k ds src)) : Finishes r (fuel+1) f m := by
  obtain ⟨addr,ha⟩ := ready
  rcases Bool.or_eq_true_iff.mp ok with arg|rd
  · unfold Graph.argOK at arg
    split at arg
    · rename_i d ptr
      obtain ⟨v,hv,cont⟩ := a.node arg
      obtain ⟨l,he,hb,hr,hacc⟩ := r.arg s.memory hv
      have hp : addr = ptr := (Option.some.inj ha).symm
      subst addr
      obtain ⟨cs,hcs,_,pass⟩ := emit_load (ds := [d]) ha he hb
      have hc : cs = [(.num v,v)] := by simpa [pull,hr] using hcs.symm
      subst cs
      refine s.next code pass (by simp [readLog,done]) hacc ?_
      intro live
      exact cont _ _ rfl ⟨live,s.agree.write,s.memory⟩
    · contradiction
  · obtain ⟨hd,hg⟩ := Bool.and_eq_true_iff.mp rd
    obtain ⟨hk,off⟩ := Bool.and_eq_true_iff.mp hd
    have hh := a.node hg
    simp only [Node.ok,s.agree.exact hk ha] at hh
    obtain ⟨ls,he,hb,acc⟩ := r.read s.memory hh.1
    obtain ⟨cs,hcs,_,pass⟩ := emit_load ha he hb
    refine s.next code pass ?_ (acc cs hcs) ?_
    · simp [readLog,done]
    · intro live
      have pc : (f.load (ds.zip cs)).adv.pc = f.pc+1 := by
        clear * - f ds cs
        induction ds generalizing f cs with
        | nil => rfl
        | cons d ds ih =>
          cases cs with
          | nil => rfl
          | cons c cs => exact ih (f := f.set d c.2) (cs := cs)
      exact hh.2 _ _ (congrArg g.atPC pc) ⟨live,s.agree.load off,s.memory⟩

theorem Pending.write {sp : Win} {k : Nat} {xs : List (Src Reg)} {src : Src Reg}
    (a : Pending r x w f.pc fuel) (s : Situated r x w f m)
    (code : r.e.code[f.pc]? = some (Line.st sp k src xs).ptx)
    (ready : Ready r.e (f.view r.e) (.st sp k src xs))
    (ok : g.line f.pc (.st sp k src xs)) : Finishes r (fuel+1) f m := by
  obtain ⟨⟨addr,ha⟩,vs,hv⟩ := ready
  obtain ⟨hk,hg⟩ := Bool.and_eq_true_iff.mp ok
  have hh := a.node hg
  simp only [Node.ok,s.agree.exact hk ha] at hh
  obtain ⟨w',hw,cont⟩ := hh
  obtain ⟨ls,he,stable⟩ := r.write s.memory hw
  obtain ⟨acc,mem⟩ := stable vs (map_shape hv).1
  refine s.next code (emit_store ha he hv) ?_ acc ?_
  · simp [putLog,done]
  · intro live
    exact cont _ _ rfl ⟨live,s.agree,mem⟩

theorem Pending.step (a : Pending r x w f.pc fuel) (s : Situated r x w f m) :
    Finishes r (fuel+1) f m := by
  obtain ⟨l,hc,rd,hg⟩ := s.fetch
  cases l with
  | stop => exact r.exit _ hc
  | jump => exact a.jump s hc rd hg
  | alu => exact a.alu s hc rd hg
  | ld => exact a.read s hc rd hg
  | st => exact a.write s hc rd hg

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Pending.read
#print axioms Flow.Pending.write
#print axioms Flow.Pending.step
end ExpLUT
