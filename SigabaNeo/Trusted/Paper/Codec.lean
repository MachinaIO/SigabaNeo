import SigabaNeo.Trusted.Paper.Alphabet

/-!
# A reversible, restricted LaTeX language

The input to the parser is the actual string inserted in the document. The command names
are visible TeX operators with braced arguments. There is no second serialization in a
comment, no untrusted macro expansion and no lookup in an author-supplied dictionary.
-/

namespace SigabaNeo.Paper.Formula

private inductive Token where
  | sym (symb : Symbol)
  | one (u : Unary)
  | two (b : Binary)
  | left | right | invalid
  deriving DecidableEq

private def Token.word : Token → String
  | .sym symb => symb.token
  | .one u => u.token
  | .two b => b.token
  | .left => "{"
  | .right => "}"
  | .invalid => ""

private def token (w : String) : Token :=
  if w == "{" then .left else if w == "}" then .right else
  match Unary.all.find? (fun u ↦ u.token == w) with
  | some u => .one u
  | none =>
    match Binary.all.find? (fun b ↦ b.token == w) with
    | some b => .two b
    | none => ((Symbol.all.find? (fun symb ↦ symb.token == w)).map Token.sym).getD .invalid

set_option maxHeartbeats 1000000 in
private theorem token_word (t : Token) : token t.word = t := by
  cases t with
  | sym symb => cases symb <;> decide
  | one u => cases u <;> decide
  | two b => cases b <;> decide
  | _ => decide

private theorem no_space (t : Token) : ' ' ∉ t.word.toList := by
  cases t with
  | sym symb => cases symb <;> decide
  | one u => cases u <;> decide
  | two b => cases b <;> decide
  | _ => decide

private def tokens : Formula → List Token
  | .atom symb => [.sym symb]
  | .unary u x => .one u :: .left :: (tokens x ++ [.right])
  | .binary b x y =>
    .two b :: .left :: (tokens x ++ [.right, .left] ++ tokens y ++ [.right])

/-- The only TeX emitted for a paper equation. -/
def latex (e : Formula) : String :=
  String.intercalate (String.singleton ' ') (e.tokens.map Token.word)

private def lex (input : String) : List Token :=
  ((input.split ' ').toList.map (·.copy)).map token

private theorem lex_latex (e : Formula) : lex e.latex = tokens e := by
  have h : ∀ w ∈ e.tokens.map Token.word, ' ' ∉ w.toList := by
    intro w hw
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw
    exact no_space t
  have hn : e.tokens ≠ [] := by cases e <;> simp [tokens]
  unfold lex latex
  rw [String.toList_split_intercalate h, ite_eq_right (by simpa using hn), List.map_map]
  simp [Function.comp_def, token_word]

private def read : Nat → List Token → Option (Formula × List Token)
  | 0, _ => none
  | _ + 1, .sym symb :: rest => some (.atom symb, rest)
  | n + 1, .one u :: .left :: rest => do
    let (x, .right :: tail) ← read n rest | none
    return (.unary u x, tail)
  | n + 1, .two b :: .left :: rest => do
    let (x, .right :: .left :: rest') ← read n rest | none
    let (y, .right :: tail) ← read n rest' | none
    return (.binary b x y, tail)
  | _ + 1, _ => none

private theorem read_tokens (e : Formula) (tail : List Token) (n : Nat)
    (h : e.tokens.length ≤ n) : read n (e.tokens ++ tail) = some (e, tail) := by
  induction e generalizing tail n with
  | atom symb =>
    cases n with
    | zero => simp [tokens] at h
    | succ => rfl
  | unary u x ih =>
    simp only [tokens, List.length_cons, List.length_append, List.length_nil] at h
    cases n with
    | zero => omega
    | succ n =>
      simp only [tokens, List.cons_append, List.append_assoc, List.nil_append, read]
      rw [ih _ n (by omega)]
      rfl
  | binary b x y ix iy =>
    simp only [tokens, List.length_cons, List.length_append, List.length_nil] at h
    cases n with
    | zero => omega
    | succ n =>
      simp only [tokens, List.cons_append, List.append_assoc, List.nil_append, read]
      rw [ix _ n (by omega)]
      simp only [Option.bind_some, Option.bind_eq_bind]
      rw [iy _ n (by omega)]
      rfl

/-- Read exactly one canonical expression. Reject trailing text and alternate spellings. -/
def parse (input : String) : Option Formula := do
  let ts := lex input
  let (e, []) ← read ts.length ts | none
  if e.latex = input then some e else none

theorem latex_roundtrip (e : Formula) : parse e.latex = some e := by
  have h := read_tokens e [] e.tokens.length (Nat.le_refl _)
  rw [List.append_nil] at h
  simp [parse, lex_latex, h]

theorem parse_iff (symb : String) (e : Formula) : parse symb = some e ↔ symb = e.latex := by
  refine ⟨?_, fun h ↦ h.symm ▸ latex_roundtrip e⟩
  simp only [parse, Option.bind_eq_bind]
  cases h : read (lex symb).length (lex symb) with
  | none => simp
  | some v =>
    obtain ⟨f, rest⟩ := v
    cases rest with
    | cons => simp
    | nil =>
      by_cases he : f.latex = symb
      · simp [he]
        rintro rfl
        exact he.symm
      · simp [he]

theorem latex_injective : ∀ {x y : Formula}, x.latex = y.latex → x = y := by
  intro x y h
  simpa only [latex_roundtrip, Option.some.injEq] using congrArg parse h

end SigabaNeo.Paper.Formula
