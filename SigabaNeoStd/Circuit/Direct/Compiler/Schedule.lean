import SigabaNeo.Trusted.Circuit.Plan
import SigabaNeoStd.Circuit.Direct.Library
import SigabaNeoStd.Circuit.ExactWork

/-! Compile public loops to scheduled NAND networks. A loop may multiply
one schedule by its trip count only when changing its index provably
preserves the whole schedule. Wire locations may still vary by iteration. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Block Fixed
open ExactWork.Formula (size_congr)
set_option autoImplicit false

def width (g : Implementation) (r : Ref) : Size :=
  ((g.buffer? r.buf).map (·.width)).getD 0

theorem width_eq (g : Implementation) (κ : Nat) (e : WiringEnv) (r : Ref) :
    (width g r).eval κ e = widthAt g κ e r := by
  unfold width widthAt
  cases g.buffer? r.buf <;> rfl

def probe (n : Nat) : Block := if n = 1 then wire 0 else any n

/-- A piece of public syntax together with the variables its gate schedule reads. -/
structure Template where
  make : WiringEnv → Plan
  uses : String → Bool
  independent : ∀ {x : String} {e e' : WiringEnv}, uses x = false →
    (∀ y, y ≠ x → e y = e' y) → (make e).schedule = (make e').schedule

namespace Template

def fixed (p : WiringEnv → Phase) (h : ∀ e e', (p e).schedule = (p e').schedule) :
    Template where
  make e := .one (p e)
  uses _ := false
  independent := fun _ _ => h _ _

def call (κ : Nat) (lib : Library) (d : Component) (ps : List Size) (src dst : List Ref) :
    Template where
  make e :=
    let args := ps.map (·.eval κ e)
    match lib d.name args with
    | none => .one .reject
    | some k => .one (.logic e (d.env args) d.inputs d.outputs src dst (d.randAt args) k)
  uses i := ps.any (·.mentions i)
  independent := by
    intro i e e' h agree
    simp at h
    have he : ps.map (·.eval κ e) = ps.map (·.eval κ e') :=
      List.map_congr_left fun s hs => size_congr κ agree s (h s hs)
    rw [he]
    dsimp only
    split <;> rfl

def select (g : Implementation) (κ : Nat) (d c a b : Ref) : Template where
  make e := .one (.select e d c a b ((width g d).eval κ e)
    (probe ((width g c).eval κ e)) (mux ((width g d).eval κ e)))
  uses i := (width g c).mentions i || (width g d).mentions i
  independent := by
    intro i e e' h agree
    rw [Bool.or_eq_false_iff] at h
    rw [size_congr κ agree _ h.1,size_congr κ agree _ h.2]
    rfl

def seq (a b : Template) : Template where
  make e := .seq (a.make e) (b.make e)
  uses i := a.uses i || b.uses i
  independent := by
    intro i e e' h agree
    rw [Bool.or_eq_false_iff] at h
    simp only [Plan.seq, a.independent h.1 agree, b.independent h.2 agree]

def rounds (n : Nat) (i : String) (a : Template) (e : WiringEnv) : Plan :=
  let f := fun j => a.make (bindVar e i j)
  if n = 0 then .skip
  else if h : a.uses i = false then
    .copies n f (fun _ => a.independent h (fun y hy => by simp [bindVar,hy]))
  else .series (List.range n) f

theorem rounds_phases (n : Nat) (i : String) (a : Template) (e : WiringEnv) :
    (rounds n i a e).phases =
      (List.range n).flatMap fun j => (a.make (bindVar e i j)).phases := by
  unfold rounds
  dsimp only
  split
  · subst n; rfl
  split
  · apply Plan.copies_phases
  · apply Plan.series_phases

theorem series_congr (l : List Nat) (f g : Nat → Plan)
    (h : ∀ i, (f i).schedule = (g i).schedule) :
    (Plan.series l f).schedule = (Plan.series l g).schedule := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg₂ Schedule.plus (h i) ih

theorem rounds_congr (n : Nat) (i : String) (a : Template) (e e' : WiringEnv)
    (h : ∀ j, (a.make (bindVar e i j)).schedule = (a.make (bindVar e' i j)).schedule) :
    (rounds n i a e).schedule = (rounds n i a e').schedule := by
  unfold rounds
  dsimp only
  split
  · rfl
  split
  · exact congrArg (Schedule.copies n) (h 0)
  · exact series_congr _ _ _ h

def loop (κ : Nat) (i : String) (n : Size) (a : Template) : Template where
  make e := rounds (n.eval κ e) i a e
  uses x := n.mentions x || (i != x && a.uses x)
  independent := by
    intro x e e' h agree
    rw [Bool.or_eq_false_iff] at h
    rw [size_congr κ agree _ h.1]
    apply rounds_congr
    intro j
    by_cases hi : i = x
    · subst i
      have he : bindVar e x j = bindVar e' x j := by
        funext y
        by_cases hy : y = x
        · simp [bindVar,hy]
        · simp [bindVar,hy,agree y hy]
      rw [he]
    · exact a.independent (by simpa [hi] using h.2) fun y hy => by simp [bindVar,agree y hy]

end Template

variable (g : Implementation) (κ : Nat) (lib : Library)

mutual
def emit : Node → Template
  | .call op ps ins outs => .call κ lib op.component ps ins outs
  | .seq ns => emitAll ns
  | .loop i n b | .parallel i n b => .loop κ i n (emit b)
  | .copy d s n => .fixed (fun e => .copy e d s (n.eval κ e)) (fun _ _ => rfl)
  | .select d c a b => .select g κ d c a b
  | .oracle channel ins outs => .fixed (fun e => .query e channel ins outs) (fun _ _ => rfl)
  | .gather .. | .until .. | .invoke .. => .fixed (fun _ => .reject) (fun _ _ => rfl)

def emitAll : List Node → Template
  | [] => ⟨fun _ => .skip,fun _ => false,fun _ _ => rfl⟩
  | n :: ns => .seq (emit n) (emitAll ns)
end

/-- A submission chooses the actual circuits in its declaration. -/
def compileWith (kernels : Library) : Family := fun spec k name =>
  match spec.algorithm? name with
  | none => .skip
  | some a => (emit spec k kernels (spec.body a)).make (spec.sizeEnv k)

def standard : Family := compileWith library

end SigabaNeo.Circuit.Direct.Compiler
