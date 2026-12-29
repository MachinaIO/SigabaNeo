import SigabaNeoStd.Circuit.Direct.Compiler.Call
import SigabaNeoStd.Circuit.Direct.Compiler.Gather
import SigabaNeoStd.Circuit.Direct.Compiler.Until
import SigabaNeoStd.Circuit.Direct.Compiler.Oracle

/-! Composition theorem for submitted NAND networks. The reference and
the circuit have equal free interaction trees for arbitrary inputs at
every public index. In particular the theorem also covers simulators. -/
namespace SigabaNeo.Circuit.Direct.Compiler
set_option autoImplicit false

mutual
theorem emit_ok (g : Implementation) (κ ops : Nat) :
    ∀ (b : Node), Supported b → wired g b = true → Compiles g κ ops b
  | .call op ps ins outs,h,hw => by
    intro e R free s hs
    rw [Supported] at h
    rw [writes] at free
    obtain ⟨k,hk,hc⟩ := h (ps.map (·.eval κ e)) (List.length_map _)
    simp only [emit,Template.call,hk]
    exact .action rfl hs (call_ok hs op ps ins outs free hw hc)
  | .seq ns,h,hw => by
    intro e R free s hs
    rw [emit,Node.run]
    exact emitAll_ok g κ ops ns (by simpa only [Supported] using h)
      (by simpa only [wired] using hw) e R (by simpa only [writes] using free) s hs
  | .loop i n b,h,hw | .parallel i n b,h,hw => by
    intro e R free s hs
    rw [Supported] at h
    rw [wired,Bool.and_eq_true] at hw
    rw [writes] at free
    rw [emit,Node.run]
    simp only [Template.loop,Template.rounds_phases]
    exact loop_ok i b hw.1 (emit_ok g κ ops b h hw.2) free (List.range (n.eval κ e)) hs
  | .until i n stop b,h,hw => by
    rw [Supported] at h
    have hb : wired g b = true := by
      simp only [wired,Bool.and_eq_true] at hw
      exact hw.2.2
    exact until_ok i n stop b hw (emit_ok g κ ops b h hb)
  | .copy d r n,_,hw => by
    intro e R free s hs
    rw [writes] at free
    simp only [emit,Template.fixed]
    exact .action rfl hs (copy_ok hs d r n (free d.buf List.mem_cons_self) hw)
  | .select d c a b,_,hw => by
    intro e R free s hs
    rw [writes] at free
    simp only [emit,Template.select]
    exact .action rfl hs (select_ok hs d c a b (free d.buf List.mem_cons_self) hw)
  | .gather d buf idx,_,_ => by
    intro e R free s hs
    rw [writes] at free
    simp only [emit,Template.gather]
    exact .action rfl hs (gather_ok hs d buf idx (free d.buf List.mem_cons_self))
  | .oracle o ins outs,_,_ => by
    intro e R free s hs
    rw [writes] at free
    simp only [emit,Template.fixed]
    exact .action rfl hs (oracle_ok hs o ins outs free)
  | .invoke ..,_,hw => by simp only [wired,Bool.false_eq_true] at hw

theorem emitAll_ok (g : Implementation) (κ ops : Nat) :
    ∀ ns : List Node, SupportedList ns → wiredAll g ns = true →
      ∀ (e : WiringEnv) (R : Locks), Free R (writesAll ns) → ∀ s, Bounded g κ e R s →
      Simulates g κ (Bounded g κ e R) ((emitAll g κ library ns).make e).phases s
        (Node.runAll g κ (Program.handler (ops := ops)) ns e s)
  | [],_,_,_,_,_,_,hs => by
    rw [Node.runAll]
    exact .skip hs
  | b::bs,h,hw,e,R,free,s,hs => by
    rw [SupportedList] at h
    rw [wiredAll,Bool.and_eq_true] at hw
    rw [writesAll] at free
    rw [emitAll,Node.runAll]
    simp only [Template.seq,seq_phases]
    exact (emit_ok g κ ops b h.1 hw.1 e R
      (fun a ha => free a (List.mem_append_left _ ha)) s hs).bind
        (emitAll_ok g κ ops bs h.2 hw.2 e R (fun a ha => free a (List.mem_append_right _ ha)))
end

variable {ops : Nat}

theorem run_ok (g : Implementation) (hg : SupportedProgram g) (hw : wiredProgram g = true)
    (κ : Nat) (name : String) (a : Algorithm) (ha : g.algorithm? name = some a)
    (args : List (Array Nat)) (u : List (Array Nat) → Tree ops) :
    finish ((standard g κ name).run g κ Program.handler name args) u =
      finish (g.run κ Program.handler name args) u := by
  have hm := List.mem_of_find?_eq_some ha
  have hc := supported_expand hg.1 (hg.2 a hm)
  have hp := List.all_eq_true.mp hw a hm
  have hpRun (p : Plan) : p.run g κ (Program.handler (ops := ops)) name args = (do
      guardM (args.length = a.inputs.length)
      guardM (g.inputsFit κ a.inputs args)
      let (s,fs) ← Steps g κ ops p.phases (g.initStore κ a.inputs args,[])
      guardM fs.isEmpty
      a.outputs.mapM (Store.get s)) := by
    rw [Plan.run,ha]
    rfl
  rw [Implementation.run_of_algorithm? _ _ _ ha,hpRun]
  by_cases hl : args.length = a.inputs.length
  · simp only [guardM,decide_eq_true hl,↓reduceIte,pure_bind]
    by_cases hi : g.inputsFit κ a.inputs args = true
    · have ht := init_ok g κ a.inputs args hi
      have h := emit_ok g κ ops (g.body a) hc hp _ (fun _ _ => True) (fun _ _ _ => trivial) _ ht
      simp only [standard,compileWith,ha,hi,↓reduceIte,pure_bind,finish_bind]
      apply h []
      intro t _
      simp
    · simp only [hi,Bool.false_eq_true,↓reduceIte,failure_bind]
  · simp only [guardM,decide_eq_false hl,Bool.false_eq_true,↓reduceIte,failure_bind]

theorem standard_correct (g : Implementation) (hg : SupportedProgram g)
    (hw : wiredProgram g = true) (κ : Nat) (name : String) :
    (standard g κ name).Implements (ops := ops) ⟨g,name,κ⟩ := by
  funext x
  simp only [Plan.interact, Program.runOracle]
  cases ha : g.algorithm? name with
  | none => rfl
  | some a =>
    let args := (Program.wordIn (Program.shapes g κ a.inputs) x).map List.toArray
    let u := fun ys : List (Array Nat) => (pure (Program.wordOf
      (ys.map Array.toList |>.zip ((Program.shapes g κ a.outputs).map (·.2)))) : Tree ops)
    have h := run_ok g hg hw κ name a ha args u
    unfold finish at h
    dsimp only
    convert h using 1 <;> congr 1 <;> funext y <;> cases y <;> rfl

end SigabaNeo.Circuit.Direct.Compiler
