import SigabaNeoStd.GPU.PTX.Decoding
import Lean.Elab.Tactic.Decide
import Lean.Elab.Command

/-! # Smaller kernel-checked proofs of the original decoder

Repeated calls to `String.splitOn`, decimal conversion and the quadratic
duplicate check dominate the proof terms produced by `cbv` on a large PTX
module. Factor these calls out into equalities proved once. The resulting
decoder step is definitionally computable for nvcc's ordinary instructions.
No runtime evaluator, compiler result or hash is trusted as a proof. -/

namespace PtxSym.Normalize

open Lean Meta Elab Tactic Command
open Lachesis Lachesis.Front

set_option maxHeartbeats 3200000
set_option maxRecDepth 60000
set_option cbv.maxSteps 30000000

def entries (t : List (String × Form)) : List (List String × Form) :=
  t.map fun (k, f) => (k.splitOn ".", f)

def lookupParts (t : List (List String × Form)) (op : List String) : Option (Form × List String) :=
  let hits := t.filterMap fun (ks, f) =>
    if op.take ks.length == ks then some (ks.length, f) else none
  match hits.foldl (fun b h => if b.all (·.1 < h.1) then some h else b) none with
  | some (n, f) => some (f, op.drop n)
  | none => none

theorem align (t : List (String × Form)) (op : List String) :
    lookupForm t op = lookupParts (entries t) op := by
  unfold lookupForm lookupParts entries
  simp only [List.filterMap_map, Function.comp_def]
  rfl

run_cmd do
  let ks := table.map fun p => p.1.splitOn "."
  elabCommand (← `(def $(mkIdent `keys) : List (List String) := $(quote ks)))

def cached (op : List String) := lookupParts (keys.zip (table.map Prod.snd)) op
theorem table_eq : entries table = keys.zip (table.map Prod.snd) := by cbv
theorem replace (op : List String) : lookupForm table op = cached op := by
  rw [align, table_eq]
  rfl

/-- Read the same digit separators as `String.Slice.isNat` using structural recursion. -/
def isNum (s : String) : Bool := Id.run do
  let mut lastWasDigit := false
  for c in s.toList do
    if c = '_' then
      if !lastWasDigit then return false
      lastWasDigit := false
    else if c.isDigit then lastWasDigit := true
    else return false
  return lastWasDigit

def numeral (s : String) : Nat :=
  if isNum s then
    s.toList.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)) 0
  else panic! "Nat expected"

theorem isNum_eq (s : String) : s.toSlice.isNat = isNum s := by
  unfold String.Slice.isNat isNum
  simp only [String.Slice.forIn_eq_forIn_toList, String.copy_toSlice]

theorem numeral_eq (s : String) : s.toNat! = numeral s := by
  unfold String.toNat! String.Slice.toNat! numeral
  rw [isNum_eq, String.Slice.foldl_eq_foldl_toList, String.copy_toSlice]
  split
  · rfl
  · rfl

def key (s : String) : Option String :=
  let ds := s.toList.reverse.takeWhile Char.isDigit
  let p := s.toList.take (s.length - ds.length)
  if ds.isEmpty || p.isEmpty then none else some s!"{String.ofList p}<{numeral (String.ofList ds.reverse) % 2 ^ 32}>"
theorem key_eq (s : String) : rangeKey s = key s := by
  unfold rangeKey key
  simp only [numeral_eq]

/-- Any collision falls back to the ordinary decoder. Distinct codes suffice. -/
def fingerprint (s : String) : Nat :=
  s.toList.foldl (fun v c => 257*v + c.toNat + 1) 0

/-- Register ranges arrive in numeric order. Remember a high-water mark
per spelling prefix. If that order is absent, use the original check. -/
def family (s : String) : ℕ :=
  (s.toList.takeWhile (· != '<')).foldl (fun v c => 257*v + c.toNat + 1) 0

abbrev Marks := List (ℕ × ℕ)
def mark (seen : Marks) (s : String) : ℕ :=
  (seen.lookup (family s)).getD 0

def bump (seen : Marks) (s : String) : Marks :=
  let p := (family s, fingerprint s)
  match seen with
  | [] => [p]
  | q :: rest => p :: if q.1 == p.1 then rest else seen

def fresh (seen : Marks) : List String → Bool
  | [] => true
  | name :: more =>
    mark seen name < fingerprint name && fresh (bump seen name) more

private theorem mark_same (seen : Marks) (s : String) :
    mark (bump seen s) s = fingerprint s := by
  cases seen <;> simp [mark, bump]

private theorem mark_mono (seen : Marks) (x y : String) (h : mark seen x < fingerprint x) :
    mark seen y ≤ mark (bump seen x) y := by
  by_cases he : family y = family x
  · have eq (z : Marks) : mark z y = mark z x := by simp [mark, he]
    rw [eq, eq, mark_same]; exact h.le
  cases seen with
  | nil => simp [mark, bump]
  | cons q rest =>
    obtain ⟨k,v⟩ := q
    by_cases ek : k = family x
    · subst k
      simp [bump, mark, List.lookup_cons, beq_eq_false_iff_ne.mpr he]
    · simp [bump, mark, List.lookup_cons, beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr ek]

theorem fresh_nodup (seen : Marks) (xs : List String) (h : fresh seen xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, mark seen x < fingerprint x := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [fresh, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hnd, hn⟩ := ih _ h.2
    refine ⟨List.nodup_cons.mpr ⟨?_,hnd⟩, ?_⟩
    · intro hx; specialize hn x hx; rw [mark_same] at hn; exact (lt_irrefl _ hn)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h'
    · exact h.1
    · exact lt_of_le_of_lt (mark_mono seen x y h.1) (hn _ h')

def unambiguous (fr : Frame) (p : String × Lachesis.Front.Bind) : Bool :=
  !((key p.1).any fun r => fr.any (·.1 == r))

def once (fr : Frame) : DM Unit := do
  if fresh [] (fr.map Prod.fst) && fr.all (unambiguous fr) then pure ()
  else Frame.once fr

theorem once_eq (fr : Frame) : (Frame.once fr : DM Unit) = once fr := by
  unfold once
  split
  · rename_i ok
    obtain ⟨h, hk⟩ := Bool.and_eq_true_iff.mp ok
    have hn := List.nodup_iff_count.mp (fresh_nodup _ _ h).1
    have hf : (fr.map Prod.fst).find? (fun s => decide ((fr.map Prod.fst).count s > 1)) = none :=
      List.find?_eq_none.mpr fun s _ => by simpa using hn s
    have hk' : fr.find? (fun (x, _) => (rangeKey x).any fun r => fr.any (·.1 == r)) = none := by
      apply List.find?_eq_none.mpr
      intro ⟨x,v⟩ hx
      have hx' := List.all_eq_true.mp hk (x,v) hx
      simp only [unambiguous, ← key_eq, Bool.not_eq_true'] at hx'
      simp [hx']
    unfold Frame.once onceEach
    rw [hf, hk']
    rfl
  · rfl

/-- Reuse the decoder definitions verbatim, changing only the calls for
which we prove replacement equalities below. Each generated definition is
type checked and the equality with the original step is proved separately. -/
private def rewriteBody (source : Name) (args : Array Expr)
    (subst : Expr → Option Expr) : TacticM Unit := do
  let some orig := (← getConstInfo source).value? | failure
  let g ← getMainGoal
  g.assign <| (mkAppN orig args).headBeta.replace subst
  replaceMainGoal []

def decodeStmt : Names → Stmt → DM (Guard Reg × Out × Rest) := by
  run_tac
    rewriteBody ``readStmt #[mkConst ``table] fun e =>
      if e.isAppOfArity ``lookupForm 1 then some (mkConst ``cached) else none

theorem read_eq (E : Names) (st : Stmt) : readStmt table E st = decodeStmt E st := by
  unfold readStmt decodeStmt
  simp only [replace]

def regs : Decl → Nat → Except String Frame := by
  run_tac
    rewriteBody ``regNamesOf #[] fun e =>
      if e.isConstOf ``rangeKey then some (mkConst ``key) else none

theorem regs_eq : regNamesOf = regs := by
  funext d n
  unfold regNamesOf regs
  simp only [key_eq]

theorem once_fun : @Frame.once DM _ _ = once := funext once_eq

def step : List PTX.SReg → Vars → BItem → ReadBodyAcc → DM (ForInStep ReadBodyAcc) := by
  run_tac
    rewriteBody ``readBodySimpleStep #[] fun e =>
      if e.isConstOf ``regNamesOf then some (mkConst ``regs)
      else if e.isAppOfArity ``Frame.once 3 then some (mkConst ``once)
      else none

theorem step_eq (used : List PTX.SReg) (V : Vars) :
    readBodySimpleStep used V = step used V := by
  funext it acc
  unfold readBodySimpleStep step
  simp only [regs_eq, once_fun]

def forRange {α : Type} (r : Std.Legacy.Range) (init : α) (f : Nat → α → Except String (ForInStep α)) :=
  forIn (List.range' r.start r.size r.step) init f

def lines : Array Stm → List (String × Nat) → Except String (List Line × Array Nat) := by
  run_tac
    rewriteBody ``bodyLines #[] fun e =>
      if e.isAppOfArity ``ForIn.forIn 5 then some (mkApp (mkConst ``forRange) e.getAppArgs[4]!)
      else none

theorem lines_eq : bodyLines = lines := by
  funext code labels
  unfold bodyLines lines forRange
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']

/-- For a closed equality, ask the kernel directly to check reflexivity.
This avoids a second, much more expensive unification pass in the elaborator. -/
elab "ptx_refl" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let_expr Eq _ _ b := t | throwError "expected an equality"
  if t.hasFVar || t.hasMVar then throwError "expected a closed equality"
  let pf ← mkEqRefl b
  let n ← withOptions (Elab.async.set · false) do mkAuxLemma [] t pf
  g.assign (mkConst n)
  replaceMainGoal []

end PtxSym.Normalize
