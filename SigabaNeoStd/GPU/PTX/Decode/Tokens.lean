import SigabaNeoStd.GPU.PTX.Decode.Normalize

/-! Cache the splitting and classification of common instruction spellings.
A cache miss always uses the original token. -/
namespace PtxSym.Normalize
open Lachesis Lachesis.Front

abbrev Description := List String × Bool × Option (Option BItem)
abbrev Dictionary := List (String × Description)

def describe (w : String) : Description :=
  (w.splitOn ".", isStmtHead (.word w), (SimpleBodyTok.label w).parse)

def dictionary (words : List String) : Dictionary :=
  words.map (fun w => (w, describe w))

def info (ds : Dictionary) (w : String) : Description :=
  (ds.lookup w).getD (describe w)

theorem info_eq (words : List String) (w : String) : info (dictionary words) w = describe w := by
  induction words with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : w = x
    · subst x
      simp [info, dictionary]
    · simpa [info, dictionary, List.lookup_cons, beq_eq_false_iff_ne.mpr h] using ih

def head (ds : Dictionary) : Tok → Bool
  | .word w => (info ds w).2.1
  | t => isStmtHead t

def stmt (ds : Dictionary) (ts : List Tok) : Option Stmt := do
  let (g, ts) := match ts with
    | .punct '@' :: .punct '!' :: .word p :: ts => (some (p, false), ts)
    | .punct '@' :: .word p :: ts => (some (p, true), ts)
    | ts => (none, ts)
  let .word op :: ts := ts | none
  let (os, []) ← if ts.isEmpty then some ([], []) else readOpds ts | none
  pure ⟨g, (info ds op).1, os⟩

def parse (ds : Dictionary) : SimpleBodyTok → Option (Option BItem)
  | .label w => (info ds w).2.2
  | .stmt (t :: ts) =>
      if head ds t && (t :: ts).all (· != .punct ';') then
        (stmt ds (t :: ts)).map (fun st => some (.stmt st))
      else none
  | c => c.parse

def parseChunk (ds : Dictionary) : List SimpleBodyTok → Option (List BItem)
  | [] => some []
  | c :: cs => do
    let ob ← parse ds c
    let rest ← parseChunk ds cs
    pure (match ob with | none => rest | some b => b :: rest)

theorem parse_eq (words : List String) (c : SimpleBodyTok) : parse (dictionary words) c = c.parse := by
  cases c with
  | pragma => rfl
  | label w => rw [parse, info_eq]; rfl
  | stmt ts =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      have hh : head (dictionary words) t = isStmtHead t := by
        cases t <;> simp [head, info_eq, describe]
      have hs : stmt (dictionary words) (t :: ts) = Stmt.of (t :: ts) := by
        simp only [stmt, Stmt.of, info_eq, describe]
        rfl
      rw [parse, hh, hs]
      rfl

theorem parseChunk_eq {words : List String} {ds : Dictionary} (h : dictionary words = ds)
    (cs : List SimpleBodyTok) : parseSimpleBodyChunk cs = parseChunk ds cs := by
  subst ds
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [parseSimpleBodyChunk, parseChunk, parse_eq, ih]; rfl

end PtxSym.Normalize
