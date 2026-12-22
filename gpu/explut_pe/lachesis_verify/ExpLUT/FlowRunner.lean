import ExpLUT.FlowProjection

/-! A resource-sensitive simulation interface for the accepted event stream, its memory and the executable drive function. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

/-- A contract on addresses, indexed by a logical memory state (e.g. a
    prefix length already initialized in a lane's private stack). -/
structure Contract where
  arg : Nat → Nat → Option Nat
  read : Nat → Win → Nat → Nat → Nat → Prop
  write : Nat → Win → Nat → Nat → Nat → Nat → Prop

abbrev Filter := Ev Loc → Bool

def Accepts (a : Filter) (o : StepOut Loc) := o.own.flatten.all a = true

/-- One instantiation connects the pure obligations to the real launch:
    exact parameter words, initialized bytes and the original event filter
    for arbitrary loads and stores, including vector stores. -/
structure Runner (g : Graph) (p : Contract) where
  e : E
  init : Init
  accept : Filter
  plan : Plan
  valid : plan.check
  code : e.code = plan.code
  proj : g.check plan
  inv : Nat → Bytes → Prop
  stop : Accepts accept done
  arg {w m k a v} : inv w m → p.arg k a = some v →
    ∃ l, e.elems (.sp .param) k 1 a = some [l] ∧ Backed init m [l] ∧
      readLE init m l = some v ∧ Accepts accept (readLog [l] [(.num v,v)])
  read {w m sp k n a} : inv w m → p.read w sp k n a →
    ∃ ls, e.elems sp k n a = some ls ∧ Backed init m ls ∧
      ∀ cs, ls.mapM (pull init m) = some cs → Accepts accept (readLog ls cs)
  write {w m sp k n a w'} : inv w m → p.write w sp k n a w' →
    ∃ ls, e.elems sp k n a = some ls ∧ ∀ vs : List Nat, vs.length = n →
      Accepts accept (putLog k ls vs) ∧ inv w' (push m ls vs k)

variable {g : Graph} {p : Contract} {r : Runner g p}
    {x : File} {w fuel : Nat} {f : Replay.Frame} {m : Bytes}

structure Situated (r : Runner g p) (x : File) (w : Nat) (f : Replay.Frame) (m : Bytes) : Prop where
  live : Live r.plan (f.view r.e)
  agree : Agrees g.track x (f.view r.e)
  memory : r.inv w m

def Finishes (r : Runner g p) (fuel : Nat) (f : Replay.Frame) (m : Bytes) : Prop :=
  ∃ res, Checked.drive r.accept r.e r.init r.e.code.toArray fuel f m = some res

theorem Situated.fetch (s : Situated r x w f m) :
    ∃ l, r.e.code[f.pc]? = some l.ptx ∧ Ready r.e (f.view r.e) l ∧ g.line f.pc l := by
  obtain ⟨l,h,c,_,rd⟩ := s.live.fetch r.valid r.code
  exact ⟨l,c,rd,projects r.proj h⟩

theorem Situated.next {l : Line} {o : StepOut Loc} {f' : Replay.Frame} {m' : Bytes}
    (s : Situated r x w f m) (code : r.e.code[f.pc]? = some l.ptx)
    (pass : Emits r.e r.init m f l o f' m') (nd : o ≠ done)
    (ok : Accepts r.accept o)
    (cont : Live r.plan (f'.view r.e) → Finishes r fuel f' m') :
    Finishes r (fuel+1) f m := by
  have h := (s.live.valid r.valid r.code (pass.valid code)).resolve_left (fun v => nd v.1)
  obtain ⟨res,finish⟩ := cont h
  obtain ⟨⟨q,hq,rfl,rfl⟩,hp⟩ := pass
  refine ⟨res,?_⟩
  unfold Accepts at ok
  rw [Checked.drive,List.getElem?_toArray,code]
  simp only [hq,ok,hp,nd,↓reduceIte]
  exact finish

theorem Runner.exit (r : Runner g p) (m : Bytes) {f : Replay.Frame}
    (code : r.e.code[f.pc]? = some Line.stop.ptx) :
    Finishes r (fuel+1) f m := by
  have hc : r.e.code[f.pc]? = some (none,.exit) := code
  have ok := r.stop
  unfold Accepts at ok
  unfold Finishes
  rw [Checked.drive,List.getElem?_toArray,hc]
  simp only [Replay.issue,ok,↓reduceIte]
  exact ⟨_,rfl⟩

/-- The pure weakest precondition of one retained node. The `both` case
    requires the continuation under both control choices. -/
def Node.ok (p : Contract) (x : File) (w : Nat) (post : Target → File → Nat → Prop) :
    Node → Prop
  | .stop => True
  | .go j => post j x w
  | .branch d j k => post (if x d != 0 then j else k) x w
  | .both j k => post j x w ∧ post k x w
  | .calc op d xs j => post j (put x d (op.apply (xs.map (value x)))) w
  | .arg k a d j => ∃ v, p.arg k a = some v ∧ post j (put x d v) w
  | .read sp k n a j => p.read w sp k n (value x a) ∧ post j x w
  | .write sp k n a j => ∃ w', p.write w sp k n (value x a) w' ∧ post j x w'

/-- A cost bound for one projected location is valid at *any* real program
    counter leading to it. The silent prefix requires its own credits. -/
def Safe (g : Graph) (p : Contract) (key : Nat) (x : File) (w budget : Nat) : Prop :=
  ∀ (r : Runner g p) (fuel : Nat) (f : Replay.Frame) (m : Bytes),
    (g.atPC f.pc).key = key → budget + (g.atPC f.pc).gap ≤ fuel →
    Situated r x w f m → Finishes r fuel f m

def Pays (g : Graph) (p : Contract) (budget : Nat) (j : Target) (x : File) (w : Nat) :=
  ∃ b, b + j.gap + 1 ≤ budget ∧ Safe g p j.key x w b

theorem Safe.more {i b n : Nat} (h : Safe g p i x w b) (le : b ≤ n) : Safe g p i x w n :=
  fun r fuel f m hkey hle hs => h r fuel f m hkey (Nat.le_trans (Nat.add_le_add_right le _) hle) hs

theorem Pays.finish {j : Target} {b : Nat} (h : Pays g p b j x w) (le : b ≤ fuel + 1)
    (he : g.atPC f.pc = j) (s : Situated r x w f m) : Finishes r fuel f m := by
  obtain ⟨n,hn,hs⟩ := h
  exact hs r fuel f m (by rw [he]) (by rw [he];omega) s

theorem emitted {i : Nat} {n : Node} (h : g.emits i n) :
    (g.atPC i).gap = 0 ∧ g.node (g.atPC i).key = n := by
  simpa [Graph.emits] using h

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Situated.fetch
#print axioms Flow.Situated.next
#print axioms Flow.Runner.exit
#print axioms Flow.Safe.more
#print axioms Flow.Pays.finish
#print axioms Flow.emitted
end ExpLUT
