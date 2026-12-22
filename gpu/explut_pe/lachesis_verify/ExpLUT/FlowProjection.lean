import ExpLUT.FlowProgress

/-! A checked projection preserving address computations and overapproximating branches. No loads, stores or exits can disappear. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

abbrev File := Reg → Nat

def put (x : File) (d : Reg) (n : Nat) : File := fun r => if r = d then n else x r

def value (x : File) : Src Reg → Nat
  | .imm n => n
  | .reg r => x r
  | .disp r w k => ofInt w (x r + k)
  | .shared _ => 0

def known (track : Nat) : Src Reg → Bool
  | .imm _ => true
  | .reg r | .disp r .. => track.testBit r
  | .shared _ => false

/-- The count is an upper bound on the number of silent instructions
    before the next observable instruction, excluding the latter. -/
structure Target where
  key : Nat
  gap : Nat
  deriving DecidableEq, Repr

/-- Projected instructions retain address computation, loop control, and every
    memory access. An untracked branch may take either edge. -/
inductive Node
  | stop
  | go (next : Target)
  | branch (r : Reg) (nz z : Target)
  | both (yes no : Target)
  | calc (op : AluOp) (d : Reg) (xs : List (Src Reg)) (next : Target)
  | arg (width a : Nat) (d : Reg) (next : Target)
  | read (sp : Win) (width count : Nat) (a : Src Reg) (next : Target)
  | write (sp : Win) (width count : Nat) (a : Src Reg) (next : Target)
  deriving DecidableEq, Repr

/-- An untrusted suggestion supplied by the control-flow extractor. -/
structure Graph where
  track : Nat
  atPC : Nat → Target
  node : Nat → Node

namespace Graph

def emits (g : Graph) (i : Nat) (n : Node) : Bool :=
  (g.atPC i).gap == 0 && decide (g.node (g.atPC i).key = n)

def skip (g : Graph) (i j : Nat) : Bool :=
  (g.atPC i).key == (g.atPC j).key && (g.atPC j).gap < (g.atPC i).gap

def branch (g : Graph) (i : Nat) (pr : Guard Reg) (j : Nat) : Node :=
  match pr with
  | none => .go (g.atPC j)
  | some (d,b) =>
    if g.track.testBit d then
      if b then .branch d (g.atPC j) (g.atPC (i+1)) else .branch d (g.atPC (i+1)) (g.atPC j)
    else .both (g.atPC j) (g.atPC (i+1))

def argOK (g : Graph) (i : Nat) (k : Nat) : Win → List Reg → Src Reg → Bool
  | .sp .param, [d], .imm a => g.emits i (.arg k a d (g.atPC (i+1)))
  | _,_,_ => false

def line (g : Graph) (i : Nat) : Line → Bool
  | .stop => g.emits i .stop
  | .jump pr j => (g.skip i j && (pr.isNone || g.skip i (i+1))) ||
      g.emits i (g.branch i pr j)
  | .alu op d xs => if g.track.testBit d then
      xs.all (known g.track) && g.emits i (.calc op d xs (g.atPC (i+1)))
    else g.skip i (i+1)
  | .ld sp k ds a => g.argOK i k sp ds a ||
      (known g.track a && ds.all (fun d => !g.track.testBit d) &&
      g.emits i (.read sp k ds.length a (g.atPC (i+1))))
  | .st sp k a xs => known g.track a &&
      g.emits i (.write sp k xs.length a (g.atPC (i+1)))

def check (g : Graph) (p : Plan) : Bool := p.rows.zipIdx.all fun t => g.line t.2 t.1

end Graph

theorem projects {g : Graph} {p : Plan} {i : Nat} {l : Line}
    (h : g.check p) (f : p.rows[i]? = some l) : g.line i l := by
  have mem : (l,i) ∈ p.rows.zipIdx :=
    List.mem_of_getElem? (i := i) (by rw [List.getElem?_zipIdx,f]; simp)
  exact List.all_eq_true.mp h _ mem

/-- The file covers only tracked, already initialized registers.
    The separate register verifier guarantees initialization when used. -/
def Agrees (track : Nat) (x : File) (s : S) : Prop :=
  ∀ d, track.testBit d → ∀ v, s.regs d = some v → x d = v

variable {track : Nat} {x : File} {s : S} {e : E} {f : Replay.Frame}

theorem Agrees.exact {a : Src Reg} {v : Nat}
    (h : Agrees track x s) (ha : known track a)
    (hv : s.val e a = some v) : value x a = v := by
  cases a with
  | imm n => exact Option.some.inj hv
  | shared n => contradiction
  | reg r => exact h _ ha _ hv
  | disp r w k =>
    cases hr : s.regs r with
    | none => simp [TState.val,hr] at hv
    | some y => simpa [value,h r ha y hr] using
        (show ofInt w (y+k) = v by simpa [TState.val,hr] using hv)

theorem Agrees.vector {as : List (Src Reg)} {vs : List Nat}
    (h : Agrees track x s) (ha : as.all (known track))
    (hv : as.mapM (s.val e) = some vs) : as.map (value x) = vs := by
  induction as generalizing vs with
  | nil => exact Option.some.inj hv
  | cons a as ih =>
    cases hx : s.val e a <;> cases hr : as.mapM (s.val e) <;> simp [hx,hr] at hv
    subst vs
    simp only [List.all_cons,Bool.and_eq_true] at ha
    rw [List.map_cons,h.exact ha.1 hx,ih ha.2 hr]

theorem frame_write (e : E) (f : Replay.Frame) (d : Reg) (v : Nat) :
    (f.set d v).view e = (f.view e).set d v := by
  simp only [Replay.Frame.view,Replay.Frame.set,TState.set,Std.HashMap.getElem?_insert]
  congr 1
  funext i
  by_cases he : d = i <;> simp [he, Ne.symm]

theorem Agrees.write {d : Reg} {v : Nat} (h : Agrees track x (f.view e)) :
    Agrees track (put x d v) ((f.set d v).view e) := by
  rw [frame_write]
  intro r hr n hn
  by_cases he : r = d
  · simpa [TState.set,he,put] using hn
  · simpa [put,he] using h r hr n (by simpa [TState.set,he] using hn)

theorem Agrees.hidden {d : Reg} {v : Nat} (h : Agrees track x (f.view e))
    (off : ¬track.testBit d) : Agrees track x ((f.set d v).view e) := by
  rw [frame_write]
  intro r hr n hn
  have he : r ≠ d := by rintro rfl; contradiction
  exact h r hr n (by simpa [TState.set,he] using hn)

theorem Agrees.load {ds : List Reg} {cs : Reads} (h : Agrees track x (f.view e))
    (off : ds.all (fun d => !track.testBit d)) :
    Agrees track x ((f.load (ds.zip cs)).view e) := by
  induction ds generalizing cs f with
  | nil => exact h
  | cons d ds ih =>
    cases cs with
    | nil => exact h
    | cons c cs =>
      simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at off
      exact ih (f := f.set d c.2) (cs := cs) (h.hidden (by simp [off.1])) off.2

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.projects
#print axioms Flow.Agrees.exact
#print axioms Flow.Agrees.vector
#print axioms Flow.frame_write
#print axioms Flow.Agrees.write
#print axioms Flow.Agrees.hidden
#print axioms Flow.Agrees.load
end ExpLUT
