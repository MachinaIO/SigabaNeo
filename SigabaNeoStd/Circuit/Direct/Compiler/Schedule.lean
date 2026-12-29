import SigabaNeo.Trusted.Circuit.Plan
import SigabaNeoStd.Circuit.Direct.Gather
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

/-- The whole source is a statically addressed input port. Its length
is the one allocated at algorithm entry, independently of loop bindings. -/
def tableLength (g : Implementation) (κ : Nat) (buf : String) :=
  ((g.buffer? buf).map fun b => b.length.eval κ (g.sizeEnv κ)).getD 0

mutual
/-- A buffer needs just one bank per round, even when written repeatedly.
Compute this set on expanded syntax without walking the iteration space. -/
def writes : Node → List String
  | .call _ _ _ dst => dst.map Ref.buf
  | .seq ns => writesAll ns
  | .loop _ _ b | .parallel _ _ b | .until _ _ _ b => writes b
  | .copy d .. | .select d .. | .gather d .. => [d.buf]
  | .oracle _ _ dst => dst.map (fun p => p.1.buf)
  | .invoke .. => []

def writesAll : List Node → List String
  | [] => []
  | n :: ns => writes n ++ writesAll ns
end

def probe (n : Nat) : Block := if n = 1 then wire 0 else any n

def nextEnable (w : Nat) : Enable where
  block := band (wire 0) (inv (seq (wire 1) (probe w)))
  dormant x h := by rw [band_bit,wire_id,h,Bool.false_and]

def bank (n w : Nat) : Bank where
  count := n
  width := w
  block := mux (n*w)
  retain := by
    intro x h i hi
    rw [mux_bit x i hi,h]
    rfl

def banks (g : Implementation) (κ : Nat) (names : List String) : Banks :=
  names.eraseDups.map fun b =>
    (b,bank (tableLength g κ b) ((width g {buf := b}).eval κ (g.sizeEnv κ)))

def advance (g : Implementation) (κ : Nat) (stop : Ref) (names : List String)
    (e : WiringEnv) : Phase :=
  .advance e stop (nextEnable ((width g stop).eval κ (g.sizeEnv κ))) (banks g κ names)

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

def lookup (e : WiringEnv) (dst : Ref) (buf : String) (idx : Ref) (n w d v : Nat) : Phase :=
  .logic e e [⟨"index",1,.const d⟩,⟨"rows",.const n,.const w⟩] [⟨"out",1,.const v⟩]
    [idx,{buf}] [dst] 0 (gatherTo n w d v)

def gather (g : Implementation) (κ : Nat) (dst : Ref) (buf : String) (idx : Ref) :
    Template where
  make e := .one (lookup e dst buf idx (tableLength g κ buf)
    ((width g {buf}).eval κ e) ((width g idx).eval κ e) ((width g dst).eval κ e))
  uses i := (width g {buf}).mentions i || (width g idx).mentions i || (width g dst).mentions i
  independent := by
    intro i e e' h agree
    simp only [Bool.or_eq_false_iff] at h
    rw [size_congr κ agree _ h.1.1,size_congr κ agree _ h.1.2,size_congr κ agree _ h.2]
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

/-- Guard interaction ports with a scoped enable wire. Commit the
candidate of the stopping round before disabling subsequent rounds. -/
def bounded (g : Implementation) (κ : Nat) (i : String) (n : Size)
    (stop : Ref) (names : List String) (a : Template) : Template :=
  .seq (.fixed (fun _ => .enter) (fun _ _ => rfl))
    (.seq (.loop κ i n (.seq a (.fixed (advance g κ stop names) (fun _ _ => rfl))))
      (.fixed (fun _ => .leave) (fun _ _ => rfl)))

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
  | .gather d buf idx => .gather g κ d buf idx
  | .until i n stop b => .bounded g κ i n stop (writes b) (emit b)
  | .invoke .. => .fixed (fun _ => .reject) (fun _ _ => rfl)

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
