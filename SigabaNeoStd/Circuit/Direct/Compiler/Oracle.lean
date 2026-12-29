import SigabaNeoStd.Circuit.Direct.Compiler.Store

/-! An oracle phase exposes the query word, suspends, then allocates the
declared reply wires. Equality holds for every answer, including short,
long and empty replies. The next phase receives the updated store. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Ops Cslib
set_option autoImplicit false
variable {g : Implementation} {κ ops : Nat} {e : WiringEnv} {s : Store} {R : Locks}

def AnswerFits (shape : Nat × Nat) (xs : List Nat) : Prop :=
  xs.length = shape.1 ∧ Fits shape.2 xs

theorem answer_ok (os : List (Nat × Nat)) (x : List Bool) :
    List.Forall₂ AnswerFits os (Program.wordIn os x) := by
  cases os with
  | nil => exact .nil
  | cons a os =>
    obtain ⟨n,w⟩ := a
    refine List.Forall₂.cons (show AnswerFits (n,w) (chunks n w x) from
      ⟨length_chunks n w x,fun _ h => lt_of_mem_chunks h⟩) ?_
    induction os with
    | nil => exact .nil
    | cons b os ih =>
      obtain ⟨m,v⟩ := b
      apply List.Forall₂.cons _ ih
      refine ⟨by simp,?_⟩
      intro y hy
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      split
      · exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · exact Nat.two_pow_pos _

theorem reply_ok (o : String) (ins : List (List Nat × Nat)) (outs : List (Nat × Nat)) :
    Related (ops := ops) (List.Forall₂ AnswerFits outs) (Program.handler.oracle o ins outs)
      (Program.handler.oracle o ins outs) := by
  simp only [Program.handler]
  split
  · split
    · intro u v h
      rw [finish_bind,finish_bind,finish_lift,finish_lift]
      congr 1
      funext y
      rw [finish_pure,finish_pure]
      exact h _ (answer_ok outs _)
    · exact .fail
  · exact .fail

theorem request_ok (hs : Bounded g κ e R s) (ins : List (Ref × Size)) :
    let fetch := fun p : Ref × Size => (do
      return (← readRef κ s e p.1 (p.2.eval κ e),widthAt g κ e p.1) : Exec ops (List Nat × Nat))
    Related (fun xs : List (List Nat × Nat) =>
      xs.all (fun (x,w) => x.all (· < 2^w)) = true) (ins.mapM fetch) (ins.mapM fetch) := by
  intro fetch
  let R := fun (_ : Ref × Size) (p : List Nat × Nat) => Fits p.2 p.1
  have r : Related (List.Forall₂ R ins) (ins.mapM fetch) (ins.mapM fetch) := by
    apply Related.mapM
    rintro ⟨a,n⟩ _
    exact (read_ok hs a (n.eval κ e)).bind (fun _ ha => .ret ha.2)
  apply r.imp
  intro xs hx
  clear r
  induction hx with
  | nil => rfl
  | @cons _ p _ _ h _ ih =>
    rcases p with ⟨x,w⟩
    rw [List.all_cons,Bool.and_eq_true]
    exact ⟨List.all_eq_true.mpr fun y hy => decide_eq_true (h y hy),ih⟩

theorem oracle_ok (hs : Bounded g κ e R s) (o : String) (ins outs : List (Ref × Size))
    (free : Free R (outs.map fun p => p.1.buf)) :
    Related (ops := ops) (Bounded g κ e R)
      (Phase.run g κ Program.handler s (.query e o ins outs))
      ((Node.oracle o ins outs).run g κ Program.handler e s) := by
  rw [Phase.run,Node.run]
  refine (request_ok hs ins).bind (fun xs hx => ?_)
  simp only [guardM,hx,↓reduceIte,pure_bind]
  let sh := fun (p : Ref × Size) => (p.2.eval κ e,widthAt g κ e p.1)
  refine (reply_ok o xs (outs.map sh)).bind fun ys hy => ?_
  have hz := List.forall₂_map_left_iff.mp hy
  simp only [decide_eq_true hz.length_eq.symm,↓reduceIte,pure_bind]
  apply Related.foldlM s hs
  rintro ⟨⟨r,n⟩,y⟩ hr t ht
  have ha : y.length = n.eval κ e ∧ Fits (widthAt g κ e r) y := List.forall₂_zip hz hr
  simp only [decide_eq_true ha.1,↓reduceIte,pure_bind]
  exact write_ok ht r (free r.buf (List.mem_map_of_mem (List.of_mem_zip hr).1)) ha.2

end SigabaNeo.Circuit.Direct.Compiler
