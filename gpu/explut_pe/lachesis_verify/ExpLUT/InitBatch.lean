import ExpLUT.InitEffects

/-! Fold through actual Checked.serial. Each active program is evaluated
from the *same* input array. Other lanes cannot change any of its inputs.
The exterior includes padding, stride gaps and every other allocation. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

structure Launch where
  a : Mode
  p : Dense.Layout
  steps : Nat
  stage : Stage
  body : Code
  fuel : Nat
  input : Words

namespace Launch

def args (g : Launch) := g.a.task.args g.p
def cfg (g : Launch) (i : Nat) := context g.a g.args g.steps i
def lane (g : Launch) (i : Nat) := g.a.lane g.p g.steps g.stage g.body i
def output (g : Launch) (i : Nat) := program g.a g.args g.steps g.body g.input i
def batch (g : Launch) := g.a.batch g.args g.body g.fuel
def out (g : Launch) := g.a.out g.p g.steps g.stage
def accept (g : Launch) := g.a.accept g.p.heap g.out
def owns (g : Launch) (i x : Nat) := Dense.ownsByte g.out g.a.n i x
def ready (g : Launch) (i : Nat) (m : Bytes) :=
  Resident (g.lane i) (g.cfg i) m g.input

structure Static (g : Launch) : Prop where
  steps : g.steps = 1 ∨ g.steps = 2
  front : g.a.Matches g.body g.a.stop
  schedule : validCode g.a g.body.toArray
  fuel : ceiling g.a ≤ g.fuel
  spaces : Spaces (g.cfg 0) g.args g.p.heap
  valued : Valued (g.cfg 0) g.args g.input

def Target (g : Launch) (i : Nat) (u : Bytes) :=
  ∀ b v, (b,v) ∈ plan (g.cfg i) → ∀ k < 8,
    let x := b.base g.args+v+k
    let y := byteOf ((g.output i).words b v) k
    g.owns i x ∧ stored g.p.heap u x = some y ∧ snapshot g.p.heap u x = some y

def Frame (g : Launch) (is : List Nat) (m u : Bytes) :=
  ∀ x, (∀ i ∈ is, ¬g.owns i x) →
    stored g.p.heap u x = stored g.p.heap m x ∧ snapshot g.p.heap u x = snapshot g.p.heap m x

structure Result (g : Launch) (is : List Nat) (m u : Bytes) : Prop where
  fresh : Fresh u
  outer : g.Frame is m u
  slots : ∀ i ∈ is, i < g.a.n → g.Target i u

variable {g : Launch} {m u v : Bytes} {is : List Nat} {i j x : Nat}

theorem Static.room (h : g.Static) :
    Dense.Room g.p (g.a.shape g.steps) g.stage g.a.task.op g.a.n :=
  Verify.room rfl h.spaces

theorem Static.exclusive (h : g.Static) (k : g.owns i x) (ne : i ≠ j) : ¬g.owns j x := by
  intro w
  apply (different h.steps h.room ne k).2.1
  simpa [owns,out,Dense.ownsByte,peOwn,PEArray.owns,List.any_eq_true] using w

theorem Static.target (h : g.Static) (hi : i < g.a.n)
    (eff : Effect (g.lane i) (g.cfg i) m u (g.output i))
    (log : unvalue (g.output i).log = (plan (g.cfg i)).reverse) : g.Target i u := by
  intro b v hv k hk
  have entry : (b,v) ∈ unvalue (g.output i).log := by simpa [log] using hv
  refine ⟨?_,eff.written entry hk⟩
  unfold unvalue at entry
  obtain ⟨⟨b',v',w⟩,mem,eq⟩ := List.mem_map.mp entry
  change (b',v') = (b,v) at eq
  cases eq
  obtain ⟨valid,own,_⟩ := eff.writes b v w mem
  exact ((region (st := g.stage) (body := g.body) h.steps hi h.spaces).write b v valid own).1
    _ (Nat.le_add_right _ k) (Nat.add_lt_add_left hk _)

theorem Static.one (h : g.Static) (fr : Fresh m) (inside : i < g.batch.grid*g.batch.dim)
    (initial : i < g.a.n → g.ready i m) :
    let w := (g.lane i).w m
    ∃ f u, run w g.fuel {pc := w.e.entry} = some ⟨f,u⟩ ∧ Fresh u ∧
      g.Frame [i] m u ∧ (i < g.a.n → g.Target i u) ∧
      ∀ j, j < g.a.n → i ≠ j → g.ready j m → g.ready j u := by
  have hf := (bounds g.a).1.trans h.fuel
  by_cases hi : i < g.a.n
  · have r : Region (g.lane i) (g.cfg i) := region h.steps hi h.spaces
    obtain ⟨f,u,ok,_,eff,logs⟩ := active_certified (l := g.lane i)
      h.steps hi h.front h.schedule h.fuel fr r h.valued (initial hi)
    exact ⟨f,u,ok,eff.fresh,fun _ missing => eff.outside r (missing i List.mem_cons_self),
      fun _ => h.target hi eff logs,
      fun _ hj ne => preserve_input h.steps h.spaces hi hj ne eff⟩
  obtain ⟨f,ok,_⟩ := padding (h := g.p.heap) (out := g.out) h.front h.spaces.fits fr inside
    (Nat.le_of_not_gt hi) hf
  exact ⟨f,m,ok,fr,fun _ _ => ⟨rfl,rfl⟩,fun ii => False.elim (hi ii),fun _ _ _ hv => hv⟩

theorem Static.fold (h : g.Static) (fr : Fresh m)
    (nd : is.Nodup) (inside : ∀ i ∈ is, i < g.batch.grid*g.batch.dim)
    (ready : ∀ i ∈ is, i < g.a.n → g.ready i m) :
    ∃ u, Checked.serial g.batch g.p.heap g.accept is m = some u ∧ g.Result is m u := by
  induction is generalizing m with
  | nil =>
    obtain ⟨fresh,st,sn⟩ := replay_wait g.p.heap m
    exact ⟨heapOnly m,rfl,fresh,fun x _ => ⟨congrFun st x,congrFun sn x⟩,by simp⟩
  | cons i is ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    have idx := inside i List.mem_cons_self
    have diff (j : Nat) (hj : j ∈ is) : i ≠ j := by rintro rfl; contradiction
    obtain ⟨f,u,ok,fresh,outer,target,next⟩ := h.one fr idx (ready i List.mem_cons_self)
    obtain ⟨v,pass,result⟩ := ih fresh nd (fun j hj => inside _ (List.mem_cons_of_mem _ hj))
      (fun j hj a => next j a (diff _ hj) (ready _ (List.mem_cons_of_mem _ hj) a))
    refine ⟨v,?_,result.fresh,?_,?_⟩
    · rw [Checked.serial,ite_eq_left idx]
      let w := (g.lane i).w m
      change (match run w g.fuel {pc := w.e.entry} with
        | none => none
        | some r => Checked.serial g.batch g.p.heap g.accept is r.bytes) = _
      rw [ok]; exact pass
    · intro x ext
      obtain ⟨a,b⟩ := result.outer x (fun j hj => ext _ (List.mem_cons_of_mem _ hj))
      obtain ⟨d,e⟩ := outer x (by simpa using ext i List.mem_cons_self)
      exact ⟨a.trans d,b.trans e⟩
    · intro j hj lt
      rcases List.mem_cons.mp hj with rfl|other
      · intro b k mem z hz
        obtain ⟨own,st,sn⟩ := target lt b k mem z hz
        obtain ⟨st',sn'⟩ := result.outer _ (fun _ inList => h.exclusive own (diff _ inList))
        exact ⟨own,st'.trans st,sn'.trans sn⟩
      exact result.slots _ other lt

end Launch

end Verify
end ExpLUT.InitPTX
