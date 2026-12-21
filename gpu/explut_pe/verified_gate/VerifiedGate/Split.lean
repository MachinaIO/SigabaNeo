import Front.Prog
import Lean

/-! Kernel-checked equality for fuelled PTX string splitting and the sm_89 directive. -/
namespace VerifiedGate
open Lachesis Lachesis.Front

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def splitFuel : Nat → String → String → String.Pos.Raw → String.Pos.Raw → String.Pos.Raw → List String → List String
  | 0,s,sep,b,i,j,r => String.splitOnAux s sep b i j r
  | k+1,s,sep,b,i,j,r =>
    if i.atEnd s then
      (b.extract s i :: r).reverse
    else if i.get s == j.get sep then
      let i := i.next s
      let j := j.next sep
      if j.atEnd sep then
        splitFuel k s sep i i 0 (b.extract s (i.unoffsetBy j)::r)
      else
        splitFuel k s sep b i j r
    else
      splitFuel k s sep b ((i.unoffsetBy j).next s) 0 r

theorem splitFuel_eq (k) : splitFuel k = String.splitOnAux := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext s sep b i j r
    rw [splitFuel,ih]
    conv => rhs; rw [String.splitOnAux]

def splitFast (s sep : String) :=
  if sep == "" then [s] else splitFuel 40 s sep 0 0 0 []

theorem splitFast_eq : splitFast = @String.splitOn := by
  funext s sep
  rw [splitFast,splitFuel_eq]
  rfl

theorem num : "89".toNat? = some 89 := by
  have h : "89".toList = ['8','9'] := by
    rw [show "89" = String.ofList ['8','9'] from rfl,String.toList_ofList]
  simp only [String.toNat?,String.Slice.toNat?,String.Slice.isNat,
    String.Slice.forIn_eq_forIn_toList, String.Slice.foldl_eq_foldl_toList,
    String.copy_toSlice,h]
  rfl

theorem sm : ∃ res, "sm_89".dropPrefix? "sm_" = some res ∧ res.toString = "89" := by
  have h : "sm_89".toList = ['s','m','_','8','9'] := by
    rw [show "sm_89" = String.ofList ['s','m','_','8','9'] from rfl,String.toList_ofList]
  have k : "sm_".toList = ['s','m','_'] := by
    rw [show "sm_" = String.ofList ['s','m','_'] from rfl,String.toList_ofList]
  cases hf : "sm_89".dropPrefix? "sm_" with
  | none =>
    rw [String.dropPrefix?_eq_dropPrefix?_toSlice, String.Slice.dropPrefix?_eq_none_iff,
      String.Slice.startsWith_string_eq_false_iff,String.copy_toSlice,h,k] at hf
    exact (hf ⟨['8','9'],rfl⟩).elim
  | some res =>
    refine ⟨res,rfl,?_⟩
    have he := congrArg String.toList (String.eq_append_of_dropPrefix?_string_eq_some hf)
    rw [String.toList_append,k,h] at he
    change res.copy = "89"
    apply String.toList_injective
    rw [show "89" = String.ofList ['8','9'] from rfl,String.toList_ofList]
    simpa using he.symm

theorem arch : (("sm_89".dropPrefix? "sm_" <|> "sm_89".dropPrefix? "compute_").bind
   (·.toString.toNat?)).any (· ≤ 75) = false := by
   obtain ⟨res,hf,he⟩ := sm
   rw [hf]
   change (res.toString.toNat?).any (· ≤ 75) = false
   rw [he,num]
   rfl

theorem sm_checked (w : String) : checkTarget "sm_89" w = .ok () := by
  unfold checkTarget
  rw [arch]
  rfl


def checkFast (w desc : String) : Except String Unit :=
  if w = "sm_89" then .ok () else checkTarget w desc

theorem check_eq : checkTarget = checkFast := by
  funext w desc
  by_cases h : w = "sm_89"
  · subst w
    simp [checkFast,sm_checked]
  · simp [checkFast,h]

/-- A list form of the string iterator, preserving the original behavior
even on invalid suffixes. Used when the declaration reader expands ranges. -/
def suffixValid (s : String) : Bool := Id.run do
  let mut lastWasDigit := false
  for c in s.toList do
    if c = '_' then
      if !lastWasDigit then return false
      lastWasDigit := false
    else if c.isDigit then
      lastWasDigit := true
    else return false
  return lastWasDigit

theorem suffixValid_eq (s : String) : s.toSlice.isNat = suffixValid s := by
  unfold String.Slice.isNat suffixValid
  simp only [String.Slice.forIn_eq_forIn_toList, String.copy_toSlice]

def numberFast (s : String) :=
  if suffixValid s then
    s.toList.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)) 0
  else s.toNat!

theorem numberFast_eq : String.toNat! = numberFast := by
  funext s
  unfold numberFast
  split
  · rename_i h
    rw [String.toNat!, String.Slice.toNat!,suffixValid_eq,ite_eq_left h,
      String.Slice.foldl_eq_foldl_toList,String.copy_toSlice]
  · rfl

/- The catalogue is extracted from the pinned decoder. Elaboration proposes
the strings, while the kernel checks every position of both lists. -/
open Lean Elab Term in
elab "instructionNames%" : term => return toExpr (table.map Prod.fst)
open Lean Elab Term in
elab "instructionParts%" : term => return toExpr (table.map fun (s,_) => s.splitOn ".")

def names : List String := instructionNames%
def parts : List (List String) := instructionParts%

theorem names_ok : table.map Prod.fst = names := by rfl'

def matchParts (t : List (String × Form)) (ps : List (List String)) (op : List String) :
    Option (Form × List String) :=
  let hits := (ps.zip (t.map Prod.snd)).filterMap fun (ks, f) =>
    if op.take ks.length == ks then some (ks.length, f) else none
  match hits.foldl (fun b h => if b.all (·.1 < h.1) then some h else b) none with
  | some (n, f) => some (f, op.drop n)
  | none => none

theorem zipParts (t : List (String × Form)) :
    ((t.map Prod.fst).map (fun s => s.splitOn ".")).zip (t.map Prod.snd) =
      t.map fun ⟨s,f⟩ => (s.splitOn ".", f) := by
  induction t with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, ih]

theorem matchParts_spec (t : List (String × Form)) (op) :
    lookupForm t op = matchParts t ((t.map Prod.fst).map (fun s => s.splitOn ".")) op := by
  unfold lookupForm matchParts
  rw [zipParts,List.filterMap_map]
  rfl

def memo (t : List (String × Form)) (op : List String) :=
  if t.map Prod.fst == names then matchParts t parts op else lookupForm t op

set_option maxRecDepth 48000 in
set_option maxHeartbeats 4600000 in
theorem parts_ok : names.map (fun s => s.splitOn ".") = parts := by
  rw [← names_ok,List.map_map,← splitFast_eq]
  decide +kernel

theorem memo_ok : lookupForm = memo := by
  funext t op
  unfold memo
  split
  · rename_i h
    rw [matchParts_spec,beq_iff_eq.mp h,parts_ok]
  · rfl

#print axioms memo_ok

/-- Register ranges have two spellings. Cache the range keys used by this
entry and fall back to the unabridged parser on every other input. -/
def rangeNames : List String :=
  ["%p","%d0","%d1","%d2","%d3","%d4","%d5","%r0","%r1","%r2","%r3","%r4","%r5",
   "%d<0>","%d<1>","%d<2>","%d<3>","%d<4>","%d<5>",
   "%r<0>","%r<1>","%r<2>","%r<3>","%r<4>","%r<5>",
   "result_ptr","accumulator","symbol","cell","table0","table1"]

open Lean Elab Term in
elab "rangeTable%" : term => return toExpr (rangeNames.filterMap fun s => (rangeKey s).map (s,·))

def ranges : List (String × String) := rangeTable%

def rangeFast (s : String) :=
  if rangeNames.contains s then ranges.lookup s else rangeKey s

theorem range_ok : rangeKey = rangeFast := by
  funext s
  unfold rangeFast
  split
  · rename_i h
    rw [List.contains_iff_mem] at h
    simp only [rangeNames,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      unfold rangeKey
      rw [numberFast_eq]
      decide +kernel
  · rfl
#print axioms range_ok

namespace Fast
open Lean Meta
abbrev Changes := NameMap (Option (Name × Name))

/-- Propagate occurrences of the proved replacement through plain definitions.
Each new version has exactly the old type. Every step uses congrArg and
transitivity, so the kernel checks the resulting equality including private
and recursive implementation helpers. -/
partial def visit (n : Name) (cache : Changes) : MetaM Changes := do
  if cache.contains n then return cache
  unless (`Lachesis.Front).isPrefixOf (privateToUserName n) do return cache
  let .defnInfo d ← getConstInfo n | return cache
  let mut final := cache.insert n none
  let mut e := d.value
  let mut eq ← mkEqRefl (← mkConstWithLevelParams n)
  let mut changed := false
  for dep in d.value.getUsedConstants do
    final ← visit dep final
    let some (some (fresh, cert)) := final[dep]? | continue
    let mut seen := false
    repeat
      let some (.const _ us) := e.find? (·.isConstOf dep) | break
      let c := mkConst dep us
      let f ← withLocalDeclD `replacement (← inferType c) fun x => do
        mkLambdaFVars #[x] (e.replace fun a => if a == c then some x else none)
      let he ← mkCongrArg f (mkConst cert us)
      eq ← mkEqTrans eq he
      e := e.replace fun a => if a == c then some (mkConst fresh us) else none
      seen := true
    changed := changed || seen
  if !changed then return final
  let fresh := `VerifiedGate.Fast.Impl ++ n
  let cert := `VerifiedGate.Fast.Eq ++ n
  addDecl (.defnDecl { d with name := fresh, value := e, all := [fresh] })
  let ty ← mkEq (← mkConstWithLevelParams n) (← mkConstWithLevelParams fresh)
  addDecl (.thmDecl {
    name := cert, type := ty, levelParams := d.levelParams, value := eq, all := [cert] })
  return final.insert n (some (fresh,cert))

theorem split_ok : @String.splitOn = splitFast := splitFast_eq.symm

def specialize (root : Name) : MetaM Unit := do
  let s : Changes := ({} : Changes).insert ``String.splitOn (some (``splitFast,``split_ok))
  let s := s.insert ``String.toNat! (some (``numberFast,``numberFast_eq))
  let s := s.insert ``lookupForm (some (``memo,``memo_ok))
  let s := s.insert ``rangeKey (some (``rangeFast,``range_ok))
  let _ ← visit root (s.insert ``checkTarget (some (``checkFast,``check_eq)))
  pure ()

end Fast

end VerifiedGate
