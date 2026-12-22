import ExpLUT.FlowRunner

/-! Control and integer arithmetic simulation for silent paths, determinate branches and arbitrary untracked branch choices. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

/-- A continuation of the concrete checker at a projected destination. -/
def Continue {g : Graph} {p : Contract} (r : Runner g p) (fuel : Nat)
    (j : Target) (x : File) (w : Nat) : Prop :=
  ∀ (f : Replay.Frame) (m : Bytes), g.atPC f.pc = j →
    Situated r x w f m → Finishes r fuel f m

structure Pending {g : Graph} {p : Contract} (r : Runner g p)
    (x : File) (w i fuel : Nat) : Prop where
  skip : ∀ j, g.skip i j → Continue r fuel (g.atPC j) x w
  next : Node.ok p x w (Continue r fuel) (g.node (g.atPC i).key)

variable {g : Graph} {p : Contract} {r : Runner g p}
    {x : File} {w fuel : Nat} {f : Replay.Frame} {m : Bytes}

theorem Node.weaken {n : Node} {post post' : Target → File → Nat → Prop}
    (h : n.ok p x w post) (le : ∀ j y v, post j y v → post' j y v) :
    n.ok p x w post' := by
  cases n <;> simp only [Node.ok] at h ⊢
  · exact le _ _ _ h
  · exact le _ _ _ h
  · exact ⟨le _ _ _ h.1,le _ _ _ h.2⟩
  · exact le _ _ _ h
  · obtain ⟨v,hv,cont⟩ := h
    exact ⟨v,hv,le _ _ _ cont⟩
  · exact ⟨h.1,le _ _ _ h.2⟩
  · obtain ⟨v,hv,cont⟩ := h
    exact ⟨v,hv,le _ _ _ cont⟩

theorem Pending.node {i : Nat} {n : Node} (a : Pending r x w i fuel) (h : g.emits i n) :
    n.ok p x w (Continue r fuel) := by
  rw [← (emitted h).2]
  exact a.next

theorem Pending.alu {op : AluOp} {d : Reg} {xs : List (Src Reg)}
    (a : Pending r x w f.pc fuel) (s : Situated r x w f m)
    (code : r.e.code[f.pc]? = some (Line.alu op d xs).ptx)
    (ready : Ready r.e (f.view r.e) (.alu op d xs))
    (ok : g.line f.pc (.alu op d xs)) : Finishes r (fuel+1) f m := by
  obtain ⟨vs,hv,hl,hu⟩ := ready
  refine s.next code (emit_alu d hv hl hu) (by simp [quiet,done]) rfl ?_
  intro live
  simp only [Graph.line] at ok
  split at ok
  · obtain ⟨ha,hm⟩ := Bool.and_eq_true_iff.mp ok
    have n := a.node hm
    simp only [Node.ok,s.agree.vector ha hv] at n
    exact n _ _ rfl ⟨live,s.agree.write,s.memory⟩
  · rename_i off
    exact a.skip _ ok _ _ rfl ⟨live,s.agree.hidden off,s.memory⟩

def dest (i j : Nat) (b : Bool) := if b then j else i+1

theorem branch_run {i j : Nat} {pr : Guard Reg} {b : Bool} {e : E} {s : S}
    {post : Target → File → Nat → Prop}
    (h : (g.branch i pr j).ok p x w post) (a : Agrees g.track x s)
    (he : pr.eval e s = some b) : post (g.atPC (dest i j b)) x w := by
  cases pr with
  | none =>
    simp [Guard.eval] at he
    subst b
    exact h
  | some pair =>
    obtain ⟨d,k⟩ := pair
    cases hd : s.regs d with
    | none => simp [Guard.eval,TState.val,hd] at he
    | some v =>
      simp only [Guard.eval,TState.val,hd,Option.map_some,Option.some.injEq] at he
      simp only [Graph.branch] at h
      split at h
      · rename_i act
        have hv := a d act v hd
        cases k <;> cases b <;> cases hn : (v != 0) <;>
          simp [dest,Node.ok,hv,hn] at he h ⊢ <;> assumption
      · cases b
        · exact h.2
        · exact h.1

theorem Pending.jump {pr : Guard Reg} {j : Nat}
    (a : Pending r x w f.pc fuel) (s : Situated r x w f m)
    (code : r.e.code[f.pc]? = some (Line.jump pr j).ptx)
    (ready : Ready r.e (f.view r.e) (.jump pr j))
    (ok : g.line f.pc (.jump pr j)) : Finishes r (fuel+1) f m := by
  obtain ⟨b,hb⟩ := ready
  refine s.next code (emit_jump j hb) (by simp [quiet,done]) rfl ?_
  intro live
  have next : Continue r fuel (g.atPC (dest f.pc j b)) x w := by
    rcases Bool.or_eq_true_iff.mp ok with silent|visible
    · obtain ⟨hi,hf⟩ := Bool.and_eq_true_iff.mp silent
      cases b with
      | true => exact a.skip _ hi
      | false =>
        cases pr with
        | none => simp [Guard.eval] at hb
        | some _ => exact a.skip _ (by simpa using hf : g.skip f.pc (f.pc+1))
    · exact branch_run (a.node visible) s.agree hb
  cases b <;> exact next _ _ rfl ⟨live,s.agree,s.memory⟩

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Node.weaken
#print axioms Flow.Pending.node
#print axioms Flow.Pending.alu
#print axioms Flow.branch_run
#print axioms Flow.Pending.jump
end ExpLUT
