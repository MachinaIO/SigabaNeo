import Mathlib.Data.List.Perm.Basic

/-! An extensional presentation of the successful dense ReplayGraph byte
contract. A missing stored byte falls back to the launch image. Private and
parameter bytes are discarded at a wait. A recorded read is a constraint,
including reads that depend on earlier writes in the same lane. -/

namespace ExpLUTReplay

inductive Loc where
  | heap (allocation offset : Nat)
  | byte (var : String) (place : Option (Nat × Option Nat)) (offset : Nat)
  deriving DecidableEq

abbrev Bytes := Loc → Option (Fin 256)

def heapOnly (m : Bytes) : Bytes
  | .heap k j => m (.heap k j)
  | .byte .. => none

def getByte (initial m : Bytes) (x : Loc) : Option Nat :=
  (m x <|> initial x).map Fin.val

def readLE (initial m : Bytes) : List Loc → Option Nat
  | [] => some 0
  | x :: xs => do return (← getByte initial m x) + 256 * (← readLE initial m xs)

def writeLE : Bytes → List Loc → Nat → Bytes
  | m, [], _ => m
  | m, x :: xs, v =>
    writeLE (fun y => if y = x then some ⟨v % 256, Nat.mod_lt _ (by decide)⟩ else m y)
      xs (v / 256)

/-- A whole access after flattening the own events. Reads check the entire
little-endian value. Both fields set means check the old value before writing.
An exit has neither field set and no locations. -/
structure Event where
  locs : List Loc
  expect : Option Nat
  store : Option Nat

/-- Dense StepOut with empty unit. Each group can contain several whole
events, for example the components of a vector instruction. -/
structure StepOut where
  own : List (List Event)

def done : StepOut := ⟨[[⟨[],none,none⟩]]⟩

def Event.writes (e : Event) : List Loc :=
  if e.store.isSome then e.locs else []

def Event.enabled (e : Event) (initial m : Bytes) : Bool :=
  match e.expect with
  | none => true
  | some v => decide (readLE initial m e.locs = some v)

def Event.put (e : Event) (m : Bytes) : Bytes :=
  match e.store with
  | none => m
  | some v => writeLE m e.locs v

def event (initial m : Bytes) (e : Event) : Option Bytes :=
  if e.enabled initial m then some (e.put m) else none

def publish (initial m : Bytes) (s : StepOut) :=
  s.own.flatten.foldlM (event initial) m

structure Packet where
  lane : Nat
  op : Event

def run (initial : Bytes) : List Packet → Bytes → Option Bytes
  | [], m => some m
  | p :: ps, m =>
    if p.op.enabled initial m then run initial ps (p.op.put m) else none

def Apart (a b : Event) := ∀ x ∈ a.writes, x ∉ b.locs

def Separated (xs : List Packet) :=
  ∀ a ∈ xs, ∀ b ∈ xs, a.lane ≠ b.lane → Apart a.op b.op

/-- Per-byte summary used by the streaming test. Each byte is either
read-only or touched exclusively by one lane. -/
def Owners (xs : List Packet) :=
  ∀ l, (∀ p ∈ xs, l ∉ p.op.writes) ∨
    ∃ i, ∀ p ∈ xs, l ∈ p.op.locs → p.lane = i

def view (i : Nat) (xs : List Packet) := xs.filter fun x => x.lane == i

/-- No invisible events, drops, duplicates or changes in the order of a
lane's accesses. There is no ordering restriction between different lanes. -/
def Weave (xs ys : List Packet) := ∀ i, view i xs = view i ys

/-- The register/control part of Complete (Run, RunBy, terminal frame, no
fault) is a predicate on a fixed trace, independent of the byte overlay.
The byte fold below is separate. The caller supplies this predicate and
a trace for each physical lane, including inactive lanes. -/
structure Batch where
  grid : Nat
  dim : Nat
  order : List Nat
  initial : Bytes
  trace : Nat → List StepOut
  cert : Nat → List StepOut → Prop

def events (b : Batch) (i : Nat) := b.trace i ++ [done]

def block (b : Batch) (i : Nat) := ((events b i).flatMap fun s => s.own.flatten).map (Packet.mk i)

def serial (b : Batch) (order : List Nat) := order.flatMap (block b)

def Complete (b : Batch) (i : Nat) (m n : Bytes) :=
  b.cert i (events b i) ∧ (events b i).foldlM (publish b.initial) m = some n

inductive Published (b : Batch) : List Nat → Bytes → Bytes → Prop
  | wait (m) : Published b [] m (heapOnly m)
  | next {i is m n u} : i < b.grid*b.dim → Complete b i m n →
      Published b is n u → Published b (i :: is) m u

def Interleaved (b : Batch) (ys : List Packet) (m n : Bytes) :=
  Weave (serial b b.order) ys ∧
  (∀ i ∈ b.order, i < b.grid*b.dim ∧ b.cert i (events b i)) ∧
  (run b.initial ys m).map heapOnly = some n

inductive History : List Batch → Bytes → Bytes → Prop
  | nil (m) : History [] m m
  | cons {b bs m n u} : Published b b.order m n → History bs n u → History (b :: bs) m u

/-- Each pair chooses a new serial order and an arbitrary interleaving at
one grid. The shared intermediate image is also required at every wait. -/
abbrev Choice := List Nat × List Packet

def Admissible (b : Batch) (c : Choice) :=
  Separated (serial b b.order) ∧ b.order.Perm c.1 ∧ Weave (serial b b.order) c.2

inductive Reordered : List Batch → List Choice → Bytes → Bytes → Prop
  | nil (m) : Reordered [] [] m m
  | cons {b bs} {c : Choice} {cs m n u} : Published b b.order m n → Published b c.1 m n →
      Interleaved b c.2 m n → Reordered bs cs n u →
      Reordered (b :: bs) (c :: cs) m u

end ExpLUTReplay

open ExpLUTReplay

/-- Whole access interleavings preserve the full overlay before the wait,
even in the presence of failed read checks. Successful serial certificates
also transport to any lane permutation and every grid of a history. -/
def ExpLUTReplaySeparation : Prop :=
  (∀ xs, Owners xs ↔ Separated xs) ∧
  (∀ (initial m : Bytes) (ss : List StepOut) (i : Nat),
    ss.foldlM (publish initial) m =
      run initial ((ss.flatMap fun s => s.own.flatten).map (Packet.mk i)) m) ∧
  (∀ (initial m : Bytes) (xs ys : List Packet), Separated xs → Weave xs ys →
      run initial xs m = run initial ys m) ∧
  (∀ (b : Batch) (m n : Bytes) (c : ExpLUTReplay.Choice),
      Published b b.order m n → Admissible b c →
      Published b c.1 m n ∧ Interleaved b c.2 m n) ∧
  (∀ (bs : List Batch) (cs : List ExpLUTReplay.Choice) (m n : Bytes),
      History bs m n → List.Forall₂ Admissible bs cs → Reordered bs cs m n)

open ExpLUTReplay
namespace ExpLUTReplayProof

private theorem outside (m : Bytes) (xs : List Loc) (v : Nat) (l : Loc)
    (h : l ∉ xs) : writeLE m xs v l = m l := by
  induction xs generalizing m v with
  | nil => rfl
  | cons x xs ih =>
    have ne : l ≠ x := fun e => h (List.mem_cons.mpr (.inl e))
    have rest : l ∉ xs := fun he => h (List.mem_cons_of_mem _ he)
    rw [writeLE, ih _ _ rest, ite_eq_right ne]

/-- Pointwise independence even if a single store lists a location repeatedly. -/
private theorem point (m n : Bytes) (xs : List Loc) (v : Nat) (l : Loc)
    (h : l ∈ xs ∨ m l = n l) : writeLE m xs v l = writeLE n xs v l := by
  induction xs generalizing m n v with
  | nil => exact h.resolve_left (by simp)
  | cons x xs ih =>
    rw [writeLE,writeLE]
    apply ih
    by_cases hl : l = x
    · exact Or.inr (by simp [hl])
    · simpa [hl] using h

private theorem untouched (a : Event) (m : Bytes) (l : Loc) (h : l ∉ a.writes) :
    a.put m l = m l := by
  cases e : a.store with
  | none => simp [Event.put,e]
  | some v =>
    simp [Event.writes,e] at h
    simpa [Event.put,e] using outside m a.locs v l h

private theorem agree (a : Event) (m n : Bytes) (l : Loc) (h : l ∈ a.writes ∨ m l = n l) :
    a.put m l = a.put n l := by
  cases e : a.store with
  | none => simpa [Event.put,e] using (show m l = n l by simpa [Event.writes,e] using h)
  | some v =>
    simp [Event.writes,e] at h
    simpa [Event.put,e] using point m n a.locs v l h

private theorem subset (a : Event) (l : Loc) (h : l ∈ a.writes) : l ∈ a.locs := by
  unfold Event.writes at h
  split at h
  · exact h
  · contradiction

private theorem owners (xs : List Packet) : Owners xs ↔ Separated xs := by
  constructor
  · intro ho a ha b hb ne l hw hl
    rcases ho l with ro | ⟨i,only⟩
    · exact ro a ha hw
    · exact ne ((only a ha (subset a.op l hw)).trans (only b hb hl).symm)
  · intro sep l
    by_cases h : ∃ a ∈ xs, l ∈ a.op.writes
    · obtain ⟨a,ha,hw⟩ := h
      right
      refine ⟨a.lane,?_⟩
      intro b hb hl
      by_contra ne
      exact sep a ha b hb (Ne.symm ne) l hw hl
    · exact .inl (fun a ha hw => h ⟨a,ha,hw⟩)

private theorem read_eq (initial m n : Bytes) (xs : List Loc)
    (h : ∀ x ∈ xs, m x = n x) : readLE initial m xs = readLE initial n xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head : getByte initial m x = getByte initial n x := by
      unfold getByte
      rw [h x List.mem_cons_self]
    rw [readLE, readLE, head, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem stable (a b : Event) (initial m : Bytes) (h : Apart a b) :
    b.enabled initial (a.put m) = b.enabled initial m := by
  have ht := read_eq initial (a.put m) m b.locs
    (fun l hl => untouched a m l (fun hw => h l hw hl))
  unfold Event.enabled
  rw [ht]

private theorem commute (a b : Event) (m : Bytes) (h : Apart a b) :
    b.put (a.put m) = a.put (b.put m) := by
  funext l
  by_cases ha : l ∈ a.writes
  · have hb : l ∉ b.writes := fun hw => h l ha (subset b l hw)
    rw [untouched b _ l hb]
    exact agree a _ _ l (.inl ha)
  · rw [untouched a (b.put m) l ha]
    exact agree b _ _ l (.inr (untouched a _ _ ha))

private theorem swap (initial m : Bytes) (a b : Packet) (xs : List Packet)
    (ab : Apart a.op b.op) (ba : Apart b.op a.op) :
    run initial (a :: b :: xs) m = run initial (b :: a :: xs) m := by
  simp only [run,stable _ _ initial m ab,stable _ _ initial m ba,commute _ _ m ab]
  split <;> simp_all

private theorem smaller {xs ys : List Packet} (h : Separated xs)
    (sub : ∀ p ∈ ys, p ∈ xs) : Separated ys :=
  fun a ha b hb => h a (sub a ha) b (sub b hb)

/-- Pull the first remaining event of a specified lane to the front.
Only events of different lanes are crossed. -/
private theorem front (initial : Bytes) (a : Packet) (xs us : List Packet)
    (sep : Separated xs) (target : view a.lane xs = a :: us) :
    ∃ zs, a ∈ xs ∧ (∀ p ∈ zs, p ∈ xs) ∧ Weave xs (a :: zs) ∧
      ∀ m, run initial xs m = run initial (a :: zs) m := by
  induction xs with
  | nil => simp [view] at target
  | cons b xs ih =>
    by_cases same : b.lane = a.lane
    · have eq : b = a := by
        simp [view,same] at target
        exact target.1
      subst b
      exact ⟨xs,List.mem_cons_self,fun _ h => List.mem_cons_of_mem _ h,
        fun _ => rfl,fun _ => rfl⟩
    · have next : view a.lane xs = a :: us := by simpa [view,same] using target
      obtain ⟨zs,ha,sub,w,hr⟩ := ih (smaller sep (fun _ h => List.mem_cons_of_mem _ h)) next
      have mem : a ∈ b :: xs := List.mem_cons_of_mem _ ha
      refine ⟨b :: zs,mem,?_,?_,?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub p hp)
      · intro i
        have hv := w i
        by_cases bi : b.lane = i
        · have ai : a.lane ≠ i := fun eq => same (bi.trans eq.symm)
          simp [view,bi,ai] at hv ⊢
          exact hv
        · simpa [view,bi,List.filter_cons] using hv
      · intro m
        calc
          _ = run initial (b :: a :: zs) m := by simp only [run,hr]
          _ = _ := swap initial m b a zs (sep b List.mem_cons_self a mem same)
            (sep a mem b List.mem_cons_self (Ne.symm same))

private theorem weave_run (initial m : Bytes) (xs ys : List Packet)
    (sep : Separated xs) (w : Weave xs ys) : run initial xs m = run initial ys m := by
  induction ys generalizing xs m with
  | nil =>
    cases xs with
    | nil => rfl
    | cons a xs => have hv := w a.lane; simp [view] at hv
  | cons a ys ih =>
    have hv : view a.lane xs = a :: view a.lane ys := by
      simpa [view] using w a.lane
    obtain ⟨zs,_,sub,v,hr⟩ := front initial a xs _ sep hv
    have rest : Weave zs ys := by
      intro i
      have eq := (v i).symm.trans (w i)
      by_cases h : a.lane = i <;> simpa [view,h] using eq
    rw [hr,run,run,ih _ zs (smaller sep sub) rest]

private theorem view_block (b : Batch) (i j : Nat) :
    view i (block b j) = if j = i then block b j else [] := by
  unfold block
  induction ((events b j).flatMap fun s => s.own.flatten) with
  | nil => simp [view]
  | cons x xs ih =>
    by_cases h : j = i <;> simp [view,h] at ih ⊢

private theorem view_cons (b : Batch) (i j : Nat) (xs : List Nat) :
    view i (serial b (j :: xs)) =
      (if j = i then block b j else []) ++ view i (serial b xs) := by
  rw [← view_block]
  simp only [serial,List.flatMap_cons,view,List.filter_append]

private theorem perm_weave (b : Batch) {xs ys : List Nat} (p : xs.Perm ys) :
    Weave (serial b xs) (serial b ys) := by
  intro i
  induction p with
  | nil => rfl
  | cons j _ ih => rw [view_cons,view_cons,ih]
  | swap j k xs =>
    by_cases h : j = k
    · subst j; rfl
    by_cases hj : j = i
    · have hk : k ≠ i := fun e => h (hj.trans e.symm)
      simp [view_cons,hj,hk]
    · simp [view_cons,hj]
  | trans _ _ ih jh => exact ih.trans jh

private theorem append_run (initial m : Bytes) (xs ys : List Packet) :
    run initial (xs ++ ys) m = (run initial xs m).bind (run initial ys) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,run]
    split
    · apply ih
    · rfl

private theorem flatten_events (initial m : Bytes) (es : List Event) (i : Nat) :
    es.foldlM (event initial) m = run initial (es.map (Packet.mk i)) m := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldlM_cons,event,List.map_cons,run]
    split
    · exact ih _
    · rfl

private theorem flatten_steps (initial m : Bytes) (ss : List StepOut) (i : Nat) :
    ss.foldlM (publish initial) m =
      run initial ((ss.flatMap fun s => s.own.flatten).map (Packet.mk i)) m := by
  induction ss generalizing m with
  | nil => rfl
  | cons s ss ih =>
    rw [List.foldlM_cons,List.flatMap_cons,List.map_append,append_run,← flatten_events]
    unfold publish
    cases h : s.own.flatten.foldlM (event initial) m with
    | none => rfl
    | some n => exact ih n

private theorem complete (b : Batch) (i : Nat) (m n : Bytes) :
    Complete b i m n ↔ b.cert i (events b i) ∧ run b.initial (block b i) m = some n := by
  unfold Complete block
  rw [flatten_steps _ _ _ i]

private theorem published (b : Batch) (order : List Nat) (m u : Bytes) :
    Published b order m u ↔
      (∀ i ∈ order, i < b.grid*b.dim ∧ b.cert i (events b i)) ∧
      (run b.initial (serial b order) m).map heapOnly = some u := by
  induction order generalizing m with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨by simp,rfl⟩
    · rintro ⟨_,h⟩
      have eq : heapOnly m = u := Option.some.inj h
      rw [← eq]
      exact .wait m
  | cons i is ih =>
    have eq : serial b (i :: is) = block b i ++ serial b is := List.flatMap_cons
    rw [eq,append_run]
    constructor
    · intro h
      cases h with
      | next bound full tail =>
        obtain ⟨hc,hb⟩ := (complete _ _ _ _).mp full
        obtain ⟨ht,he⟩ := (ih _).mp tail
        refine ⟨?_,by rw [hb]; exact he⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨bound,hc⟩
        · exact ht j hj
    · rintro ⟨good,hr⟩
      cases h : run b.initial (block b i) m with
      | none => simp [h] at hr
      | some n =>
        have head := good i List.mem_cons_self
        exact .next head.1 ((complete _ _ _ _).mpr ⟨head.2,h⟩) ((ih n).mpr
          ⟨fun j hj => good j (List.mem_cons_of_mem _ hj),by rw [h] at hr; exact hr⟩)

private theorem transport (b : Batch) (m n : Bytes) (c : ExpLUTReplay.Choice)
    (h : Published b b.order m n) (ok : Admissible b c) :
    Published b c.1 m n ∧ Interleaved b c.2 m n := by
  obtain ⟨sep,perm,w⟩ := ok
  obtain ⟨good,hr⟩ := (published b b.order m n).mp h
  constructor
  · apply (published b c.1 m n).mpr
    exact ⟨fun i hi => good i (perm.mem_iff.mpr hi),by
      rw [← weave_run b.initial m _ _ sep (perm_weave b perm)]
      exact hr⟩
  · exact ⟨w,good,by rw [← weave_run b.initial m _ _ sep w]; exact hr⟩

end ExpLUTReplayProof

open ExpLUTReplayProof

namespace ExpLUT

theorem replay_separation : ExpLUTReplaySeparation := by
  refine ⟨owners,flatten_steps,weave_run,transport,?_⟩
  intro bs cs m n history choices
  induction history generalizing cs with
  | nil =>
    cases choices
    exact .nil _
  | cons head _ ih =>
    cases choices with
    | cons ok rest =>
      obtain ⟨perm,woven⟩ := transport _ _ _ _ head ok
      exact .cons head perm woven (ih _ rest)

#print axioms replay_separation
end ExpLUT
