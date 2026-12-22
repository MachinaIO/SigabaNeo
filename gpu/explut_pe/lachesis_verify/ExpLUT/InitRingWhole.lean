import ExpLUT.InitRingDirect

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Formula
open Direct

theorem group_mem (i : Nat) : group i ∈ [1,9,17,25] := by
  simp [group];omega

theorem fold_good {v : Expr} {f : Expr → Nat → Expr} {n : Nat} (start : Good v)
    (step : ∀ i < n, ∀ z, Good z → Good (f z i)) :
    Good ((List.range n).foldl f v) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [List.range_succ,List.foldl_append]
    exact step n (by omega) _ (ih fun i hi => step i (by omega))

theorem key_good (l n i s : Nat) : Good (keygen l n i s) := by
  unfold keygen
  dsimp only
  refine ⟨group_mem _,?_,trivial⟩
  refine fold_good (fold_good ?_ ?_) ?_
  · split
    · apply fold_good (by trivial)
      intro _ _ _ prev;exact ⟨prev,trivial,trivial⟩
    · trivial
  · intro _ _ z prev
    apply fold_good prev
    intro _ _ y hy
    split
    · exact ⟨⟨trivial,trivial⟩,hy,⟨group_mem _,trivial⟩,trivial⟩
    · exact ⟨hy,⟨group_mem _,trivial⟩,trivial⟩
  · intro _ _ z prev
    exact ⟨prev,⟨group_mem _,trivial⟩,trivial⟩

theorem companion_good (l n i : Nat) : Good (companion l n i) := by
  unfold companion bottom
  dsimp only
  split_ifs <;> simp only [Good,group_mem,pk,ct,mac,secret,true_and]

theorem principal_good (c : Context) : Good (principal c) := by
  unfold principal;dsimp only
  cases c.a.task
  · trivial
  · exact companion_good _ _ _
  · trivial
  · exact key_good _ _ _ _

theorem fields_good (c : Context) {f : Target} (h : f ∈ fields c) : Good f.expr := by
  unfold fields at h;split at h
  · rw [List.mem_singleton] at h;subst f;exact principal_good c
  rcases List.mem_cons.mp h with rfl|rest
  · exact principal_good c
  rcases List.mem_append.mp rest with msg'|row'
  · split at msg'
    · rw [List.mem_singleton] at msg';subst f
      simp only [msg,message];split <;> trivial
    simp at msg'
  split at row'
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp row'
    simp only [row,helper,lower]
    split_ifs <;> simp only [Good,mac,pk,ct,secret,group_mem,true_and]
  simp at row'

end Formula

open Replay LachesisReplayLink

def WholeGrid (g : Launch) (u : Bytes) (a : Basis) :=
  ∀ i < g.a.n, ∀ f ∈ Formula.fields (g.cfg i), ∀ t < f.count, ∀ j < 16,
    let v := Direct.coeff a g.input g.a.L f.count f.expr t j
    v < a.table.q t ∧ g.At u i (g.a.origin g.p+(f.offset+Layout.index t j)) v

theorem whole_of_output {g : Launch} {u : Bytes} {a : Basis}
    (ok : Fourier.Valid a.table g.a.L) (hw : Supplied g a)
    (out : Output g u a) : WholeGrid g u a := by
  intro i hi f hf t ht j hj
  have init : Initial a (environment g i) g.a.L := ⟨hw.toEncoded,hw.low⟩
  have ready := hw.sources i hi f hf
  have hn : f.count ≤ 2*g.a.L := (Formula.geometry (c := g.cfg i) hi hf).1
  have eq : f.value a g.input g.a.L t j = Direct.coeff a g.input g.a.L f.count f.expr t j :=
    Direct.agrees init ok f.expr hn ready (Formula.fields_good _ hf) t ht j hj
  have atWord := out _ hi _ hf t ht j hj
  dsimp only at atWord
  rw [eq] at atWord
  exact atWord

theorem whole_grid {mode : Mode} {p : Dense.Plan} {steps : Nat} {m : Bytes} {st : Stage}
    {a : Basis}
    (code : codeReady mode (p.kernel mode.task.kind))
    (check : Formula.verify mode (p.kernel mode.task.kind).body.toArray)
    (budget : ceiling mode ≤ p.fuel)
    (inputs : Input mode p.toLayout steps m)
    (hw : Supplied (actual mode p steps st m) a)
    (ok : Fourier.Valid a.table mode.L) :
    let g := actual mode p steps st m
    ∃ u, SegmentRun p (mode.shape steps) [(st,.grid mode.task.op mode.n)] m u ∧
      g.Published m u ∧ WholeGrid g u a ∧ stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) := by
  obtain ⟨u,run,pub,body,rest⟩ := grid code check budget inputs hw
  exact ⟨u,run,pub,whole_of_output ok hw body,rest⟩
end ExpLUT.InitPTX.Ring
