import SigabaNeoStd.Circuit.Direct.Compiler.Banks
import SigabaNeoStd.Circuit.Direct.Compiler.Simulation

/-! A post-test loop. The body sees the old enable. The mux commits its
result even on the stopping iteration. Only the next round sees the new bit.
The induction is over public iteration indices, with no case enumeration
of the data, draws, or possible oracle transcripts. -/
namespace SigabaNeo.Circuit.Direct.Compiler
set_option autoImplicit false
variable {g : Implementation} {κ ops : Nat} {e : WiringEnv} {s t : Store} {R : Locks}

private def saved (s : Store) (done : Bool) (fs : Stack) : Store × Stack :=
  (s,⟨!done,s⟩ :: fs)

private noncomputable def afterBody (κ ops : Nat) (e : WiringEnv) (r : Ref)
    (done : Bool) (s t : Store) : Exec ops (Store × Bool) :=
  if done then pure (s,true) else do
    let c ← readRef κ t e r 1
    return (t,c.headD 0 ≠ 0)

private theorem advance_ok {names : List String} (hs : Bounded g κ e R s)
    (ht : Bounded g κ e (protect names s) t) (free : Free R names)
    (hn : (g.buffers.map Buffer.name).Nodup) (stop : Ref) (done : Bool) (fs : Stack)
    (u : Store × Stack → Tree ops) (v : Store × Bool → Tree ops)
    (he : ∀ a d, Bounded g κ e R a → u (saved a d fs) = v (a,d)) :
    finish (Phase.tick g κ Program.handler (t,⟨!done,s⟩ :: fs) (advance g κ stop names e)) u =
      finish (afterBody κ ops e stop done s t) v := by
  cases done
  · simp only [advance,Phase.tick,Bool.not_false,↓reduceIte,afterBody,Bool.false_eq_true,
      commit_ok hs ht hn true,finish_bind]
    refine (read_ok ht stop 1) _ _ (fun c hc => ?_)
    have hc' := hc.1
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hc'
    have hfit := hc.2 a List.mem_cons_self
    have hw : (width g stop).eval κ (g.sizeEnv κ) = widthAt g κ e stop := by
      rw [width_eq]
      unfold widthAt
      cases h : g.buffer? stop.buf with
      | none => rfl
      | some b =>
        simp only [Option.map_some,Option.getD_some,ht.widths b (List.mem_of_find?_eq_some h)]
    simp only [List.headD,finish_pure,hw,next_bit hfit,Bool.true_and]
    exact he _ _ (ht.unpin hs free)
  · simp only [advance,Phase.tick,Bool.not_true,↓reduceIte,afterBody,Bool.false_eq_true,
      commit_ok hs ht hn false,pure_bind,finish_pure]
    rw [Enable.dormant _ _ (by rfl)]
    exact he s true hs

private noncomputable def sourceRound (g : Implementation) (κ ops : Nat) (i : String)
    (b : Node) (stop : Ref) (e : WiringEnv) (z : Store × Bool) (j : Nat) :
    Exec ops (Store × Bool) :=
  if z.2 then pure (z.1,true) else do
    let t ← b.run g κ Program.handler (bindVar e i j) z.1
    let c ← readRef κ t (bindVar e i j) stop 1
    return (t,c.headD 0 ≠ 0)

private def roundPhases (g : Implementation) (κ : Nat) (i : String)
    (b : Node) (stop : Ref) (e : WiringEnv) (j : Nat) :=
  let f := bindVar e i j
  ((emit g κ library b).make f).phases ++ [advance g κ stop (writes b) f]

private theorem round_ok (i : String) (b : Node) (stop : Ref) (hi : stable g i = true)
    (hn : (g.buffers.map Buffer.name).Nodup) (hb : Compiles g κ ops b)
    (free : Free R (writes b)) (hs : Bounded g κ e R s) (done : Bool) (fs : Stack)
    (j : Nat) (u : Store × Stack → Tree ops) (v : Store × Bool → Tree ops)
    (he : ∀ a d, Bounded g κ e R a → u (saved a d fs) = v (a,d)) :
    finish (Steps g κ ops (roundPhases g κ i b stop e j) (saved s done fs)) u =
      finish (sourceRound g κ ops i b stop e (s,done) j) v := by
  let f := bindVar e i j
  have hx : Bounded g κ f R s := (Bounded.bindVar_iff hi j).mpr hs
  have allow : Free (protect (writes b) s) (writes b) := fun _ h _ h' => (h' h).elim
  have h := hb f _ allow s (hx.pin (writes b))
  let stack : Stack := ⟨!done,s⟩ :: fs
  let p := advance g κ stop (writes b) f
  have step := h stack (fun z => finish (Steps g κ ops [p] z) u)
    (fun t => finish (afterBody κ ops f stop done s t) v) (fun t ht => by
      rw [one_step]
      exact advance_ok hx ht free hn stop done fs u v
        (fun a d ha => he a d ((Bounded.bindVar_iff hi j).mp ha)))
  unfold roundPhases
  dsimp only
  rw [join_steps,finish_bind]
  change finish _ (fun z => finish (Steps g κ ops [p] z) u) = _
  refine step.trans ?_
  cases done <;> simp [stack,enabled,sourceRound,afterBody,finish_bind,f]

private theorem rounds_ok (i : String) (b : Node) (stop : Ref) (hi : stable g i = true)
    (hn : (g.buffers.map Buffer.name).Nodup) (hb : Compiles g κ ops b)
    (free : Free R (writes b)) (hs : Bounded g κ e R s) (done : Bool) (fs : Stack)
    (js : List Nat) (u : Store × Stack → Tree ops) (v : Store × Bool → Tree ops)
    (he : ∀ a d, Bounded g κ e R a → u (saved a d fs) = v (a,d)) :
    finish (Steps g κ ops (js.flatMap (roundPhases g κ i b stop e)) (saved s done fs)) u =
      finish (js.foldlM (sourceRound g κ ops i b stop e) (s,done)) v := by
  induction js generalizing s done with
  | nil =>
    change finish (pure (saved s done fs)) _ = finish (pure (s,done)) _
    rw [finish_pure,finish_pure,he _ _ hs]
  | cons j js ih =>
    rw [List.flatMap_cons,join_steps,List.foldlM_cons,finish_bind,finish_bind]
    exact round_ok i b stop hi hn hb free hs done fs j _ _ (fun a d ha => ih ha d)

private theorem stopped (g : Implementation) (κ ops : Nat) (i : String) (b : Node)
    (stop : Ref) (e : WiringEnv) (s : Store) (js : List Nat) :
    js.foldlM (sourceRound g κ ops i b stop e) (s,true) = pure (s,true) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldlM_cons,sourceRound,ite_eq_left rfl,pure_bind,ih]

theorem seq_phases (a b : Plan) : (a.seq b).phases = a.phases ++ b.phases := rfl
theorem one_phases (p : Phase) : (Plan.one p).phases = [p] := rfl

theorem until_ok (i : String) (n : Size) (stop : Ref) (b : Node)
    (hw : wired g (.until i n stop b) = true) (hb : Compiles g κ ops b) :
    Compiles g κ ops (.until i n stop b) := by
  simp only [wired,Bool.and_eq_true,decide_eq_true_eq] at hw
  intro e R free s hs fs u v he
  rw [writes] at free
  let js := List.range (n.eval κ e)
  let exit := fun z => finish (Steps g κ ops [.leave] z) u
  have h := rounds_ok i b stop hw.2.1 hw.1 hb free hs (!enabled fs) fs js exit
    (fun z => v z.1) (fun a d ha => by
      unfold exit
      rw [one_step]
      change finish (pure (a,fs)) u = v a
      rw [finish_pure,he a ha])
  simp only [emit,Template.bounded,Template.seq,Template.fixed,Template.loop,
    seq_phases,one_phases,Template.rounds_phases]
  rw [join_steps,one_step,finish_bind]
  simp only [Phase.tick,finish_pure]
  rw [join_steps,finish_bind]
  simp only [saved,Bool.not_not] at h
  refine h.trans ?_
  cases hfs : enabled fs
  · simp only [Bool.not_false,stopped,finish_pure,Bool.false_eq_true,↓reduceIte]
  · rw [Node.run,ite_eq_left rfl,finish_bind]
    change finish (js.foldlM (sourceRound g κ ops i b stop e) (s,false)) _ = _
    congr 1

end SigabaNeo.Circuit.Direct.Compiler

namespace SigabaNeo.Circuit.Direct.Compiler
open Block
set_option autoImplicit false

/-- Total bit width of the distinct buffers which can change in the body. -/
def storedBits (g : Implementation) (κ : Nat) (names : List String) :=
  (names.eraseDups.map fun b => tableLength g κ b * (width g {buf := b}).eval κ (g.sizeEnv κ)).sum

theorem banks_work (g : Implementation) (κ : Nat) (names : List String) :
    (bankSchedule (banks g κ names)).count = 4 * storedBits g κ names := by
  unfold banks storedBits
  generalize names.eraseDups = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,bankSchedule,List.foldr_cons,Fixed.Schedule.count,
      List.sum_cons,Nat.mul_add] at ih ⊢
    rw [ih]
    change (_ * _)*4 + _ = 4 * (_ * _) + _
    rw [Nat.mul_comm _ 4]

theorem advance_work (g : Implementation) (κ : Nat) (stop : Ref) (names : List String)
    (e : WiringEnv) :
    let d := (width g stop).eval κ (g.sizeEnv κ)
    (advance g κ stop names e).work =
      (if d = 1 then 0 else 3*d) + 3 + 4 * storedBits g κ names := by
  intro d
  change (nextEnable d).block.work + (bankSchedule (banks g κ names)).count = _
  rw [banks_work]
  have h : (probe d).work = if d = 1 then 0 else 3*d := by
    unfold probe
    split
    · rfl
    · change 0 + d*3 = _
      omega
  change (0 + ((0 + (probe d).work) + 1) + 1 + 1) + _ = _
  rw [h]
  omega

/-- Charge each installed round, even when the first one already stops.
Index-dependent bodies need not have the same size. -/
theorem until_work (g : Implementation) (κ : Nat) (lib : Library)
    (i : String) (n : Size) (stop : Ref) (b : Node) (e : WiringEnv) :
    ((emit g κ lib (.until i n stop b)).make e).work =
      ((List.range (n.eval κ e)).map fun j =>
        ((emit g κ lib b).make (bindVar e i j)).work +
          (advance g κ stop (writes b) (bindVar e i j)).work).sum := by
  rw [Plan.work_exact]
  simp only [emit,Template.bounded,Template.seq,Template.fixed,Template.loop,seq_phases,
    one_phases,Template.rounds_phases,List.map_append,List.sum_append,List.map_singleton,
    List.sum_singleton,show Phase.enter.work = 0 from rfl,show Phase.leave.work = 0 from rfl,
    Nat.zero_add,Nat.add_zero]
  generalize List.range _ = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.map_nil,List.sum_nil,Nat.add_zero,ih,← Plan.work_exact]

end SigabaNeo.Circuit.Direct.Compiler
