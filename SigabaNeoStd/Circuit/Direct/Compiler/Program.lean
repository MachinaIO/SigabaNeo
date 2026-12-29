import SigabaNeoStd.Circuit.Direct.Compiler.Call
import SigabaNeoStd.Circuit.Direct.Compiler.Glue
import SigabaNeoStd.Circuit.Direct.Compiler.Oracle

/-! Composition theorem for submitted NAND networks. The reference and
the circuit have equal free interaction trees for arbitrary inputs at
every public index. In particular the theorem also covers simulators. -/
namespace SigabaNeo.Circuit.Direct.Compiler
set_option autoImplicit false
variable {g : Implementation} {κ ops : Nat} {e : WiringEnv} {s : Store}

noncomputable abbrev Steps (g : Implementation) (κ ops : Nat) (ps : List Phase) (s : Store) : Exec ops Store :=
  ps.foldlM (Phase.run g κ Program.handler) s

theorem one_step (p : Phase) :
    Steps g κ ops (Plan.one p).phases s =
      Phase.run g κ (Program.handler (ops := ops)) s p := by
  change List.foldlM _ _ [p] = _
  simp only [List.foldlM_cons,List.foldlM_nil,bind_pure]

theorem join_steps (a b : List Phase) :
    Steps g κ ops (a ++ b) s = (Steps g κ ops a s >>= Steps g κ ops b) :=
  List.foldlM_append

theorem loop_ok (i : String) (b : Node) (hi : stable g i = true)
    (hb : ∀ (e : WiringEnv) (t : Store), Bounded g κ e t →
      Related (ops := ops) (Bounded g κ e)
        (Steps g κ ops ((emit g κ library b).make e).phases t)
        (b.run g κ Program.handler e t)) (js : List Nat) (hs : Bounded g κ e s) :
    Related (ops := ops) (Bounded g κ e)
      (Steps g κ ops (js.flatMap fun j => ((emit g κ library b).make (bindVar e i j)).phases) s)
      (js.foldlM (fun t j => b.run g κ Program.handler (bindVar e i j) t) s) := by
  induction js generalizing s with
  | nil => exact .ret hs
  | cons j js ih =>
    rw [List.flatMap_cons,join_steps,List.foldlM_cons]
    refine (hb _ _ ((Bounded.bindVar_iff hi j).mpr hs)).bind fun t ht => ?_
    exact ih ((Bounded.bindVar_iff hi j).mp ht)

mutual
theorem emit_ok (g : Implementation) (κ ops : Nat) :
    ∀ (b : Node), Supported b → wired g b = true →
      ∀ (e : WiringEnv) (s : Store), Bounded g κ e s →
      Related (ops := ops) (Bounded g κ e)
        (Steps g κ ops ((emit g κ library b).make e).phases s)
        (b.run g κ Program.handler e s)
  | .call op ps ins outs,h,hw,e,s,hs => by
    rw [Supported] at h
    obtain ⟨k,hk,hc⟩ := h (ps.map (·.eval κ e)) (List.length_map _)
    simp only [emit,Template.call,hk,one_step]
    exact call_ok hs op ps ins outs hw hc
  | .seq ns,h,hw,e,s,hs => by
    rw [emit,Node.run]
    exact emitAll_ok g κ ops ns (by simpa only [Supported] using h)
      (by simpa only [wired] using hw) e s hs
  | .loop i n b,h,hw,e,s,hs | .parallel i n b,h,hw,e,s,hs => by
    rw [Supported] at h
    rw [wired,Bool.and_eq_true] at hw
    rw [emit,Node.run]
    simp only [Template.loop,Template.rounds_phases]
    exact loop_ok i b hw.1 (emit_ok g κ ops b h hw.2) (List.range (n.eval κ e)) hs
  | .copy d r n,_,hw,e,s,hs => by
    simp only [emit,Template.fixed,one_step]
    exact copy_ok hs d r n hw
  | .select d c a b,_,hw,e,s,hs => by
    simp only [emit,Template.select,one_step]
    exact select_ok hs d c a b hw
  | .oracle o ins outs,_,_,e,s,hs => by
    simp only [emit,Template.fixed,one_step]
    exact oracle_ok hs o ins outs
  | .gather ..,_,hw,_,_,_ | .until ..,_,hw,_,_,_ | .invoke ..,_,hw,_,_,_ => by
    simp only [wired,Bool.false_eq_true] at hw

theorem emitAll_ok (g : Implementation) (κ ops : Nat) :
    ∀ ns : List Node, SupportedList ns → wiredAll g ns = true →
      ∀ (e : WiringEnv) (s : Store), Bounded g κ e s →
      Related (ops := ops) (Bounded g κ e)
        (Steps g κ ops ((emitAll g κ library ns).make e).phases s)
        (Node.runAll g κ Program.handler ns e s)
  | [],_,_,_,_,hs => by
    rw [Node.runAll]
    exact .ret hs
  | b::bs,h,hw,e,s,hs => by
    rw [SupportedList] at h
    rw [wiredAll,Bool.and_eq_true] at hw
    rw [emitAll,Node.runAll]
    have eq (x y : Plan) : (x.seq y).phases = x.phases ++ y.phases := rfl
    simp only [Template.seq,eq,join_steps]
    exact (emit_ok g κ ops b h.1 hw.1 e s hs).bind (emitAll_ok g κ ops bs h.2 hw.2 e)
end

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
      let s ← Steps g κ ops p.phases (g.initStore κ a.inputs args)
      a.outputs.mapM (Store.get s)) := by
    rw [Plan.run,ha]
    rfl
  rw [Implementation.run_of_algorithm? _ _ _ ha,hpRun]
  by_cases hl : args.length = a.inputs.length
  · simp only [guardM,decide_eq_true hl,↓reduceIte,pure_bind]
    by_cases hi : g.inputsFit κ a.inputs args = true
    · have ht := init_ok g κ a.inputs args hi
      have h := emit_ok g κ ops (g.body a) hc hp _ _ ht
      simp only [standard,compileWith,ha,hi,↓reduceIte,pure_bind,finish_bind]
      exact h _ _ fun _ _ => rfl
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
