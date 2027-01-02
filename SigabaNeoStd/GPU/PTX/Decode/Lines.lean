import SigabaNeoStd.GPU.PTX.Decode.Normalize

/-! Linear traversal of the statement array during checked branch resolution.
The PTX loop recognizer still sees the original statement positions. -/
namespace PtxSym.Normalize

open Lachesis Lachesis.Front

private abbrev Labels := List (String × ℕ)
private abbrev Position := Array Line × Array ℕ × ℕ

private def emit (g : Guard Reg) : Out → List Line
  | .ins is => is.map (Line.ins g)
  | .bra l => [Line.bra g l]
  | .brx i t => [Line.brx g i t]
  | .query _ sc d a ph x h => [Line.ins g (.test sc d a ph x h)]
  | .ret => [Line.ins g .exit]

private def probe (code : Array Stm) (labels : Labels) (pc : ℕ) :=
  let labelled := fun q => labels.any (·.2 == q)
  if labelled pc then loopAt code (labels.lookup ·) labelled pc else pure none

private def flags : Labels → ℕ
  | [] => 0
  | (_,k)::ls => 2^k ||| flags ls

private theorem seen_eq (labels : Labels) : (fun q => labels.any (·.2 == q)) =
    (flags labels).testBit := by
  funext q
  induction labels with
  | nil => simp [flags]
  | cons x xs ih =>
    simp only [List.any_cons, flags, Nat.testBit_or, Nat.testBit_two_pow, ih]
    apply Bool.eq_iff_iff.mpr; simp

open Lean Meta Elab Tactic in
private def loopWith (fetch : Array Stm → ℕ → Option Stm) :
    Array Stm → (String → Option ℕ) → (ℕ → Bool) → ℕ →
    Except String (Option (List (Instr Reg) × ℕ)) := by
  run_tac
    let some defn := (← getConstInfo ``loopAt).value? | failure
    let some f := (← getLCtx).findFromUserName? `fetch | failure
    let g ← getMainGoal
    g.assign <| defn.replace fun e =>
      if e.isAppOfArity ``getElem? 7 then
        some (mkApp2 (mkFVar f.fvarId) e.getAppArgs[5]! e.getAppArgs[6]!)
      else none
    replaceMainGoal []

private def closer (c : Array Stm) (tail : List Stm) (pc : ℕ) (_code : Array Stm) (q : ℕ) :=
  if pc ≤ q then tail[q-pc]? else c[q]?

private theorem closer_eq (c : Array Stm) (pc : ℕ) (tail : List Stm) (h : c.toList.drop pc = tail) :
    closer c tail pc = (fun _ q => c[q]?) := by
  funext code q
  unfold closer
  split
  · rename_i hq
    rw [← h, List.getElem?_drop, Nat.add_sub_of_le hq, Array.getElem?_toList]
  · rfl

private def fastProbe (code : Array Stm) (labels : Labels) (pc : ℕ) (tail : List Stm) :=
  if (flags labels).testBit pc then
    loopWith (closer code tail pc) code (labels.lookup ·) (flags labels).testBit pc
  else pure none

private theorem probe_eq (code : Array Stm) (labels : Labels) (pc : ℕ) (tail : List Stm)
    (h : code.toList.drop pc = tail) : probe code labels pc = fastProbe code labels pc tail := by
  unfold probe fastProbe
  rw [closer_eq _ _ _ h]
  rw [← seen_eq]
  rfl

private def stepLine (code : Array Stm) (labels : Labels)
    (_ : ℕ) (st : Position) : Except String (ForInStep Position) := do
  let out := st.1
  let pos := st.2.1
  let pc := st.2.2
  let some (g,o) := code[pc]? | return .done (out,pos,pc)
  match ← probe code labels pc with
  | some (is,k) =>
    return .yield (out ++ (is.map (Line.ins none)).toArray, pos ++ (List.replicate k out.size).toArray, pc+k)
  | none => return .yield (out ++ (emit g o).toArray, pos.push out.size, pc+1)

private def finish (r : Except String Position) : Except String (List Line × Array ℕ) :=
  r.bind fun st => pure (st.1.toList, st.2.1)

private def collectLines (code : Array Stm) (labels : Labels) :
    List ℕ → ℕ → ℕ → List Stm → Except String (List Line × List ℕ)
  | [], _, _, _ => pure ([], [])
  | _::_, _, _, [] => pure ([], [])
  | _::fuel, pc, n, (g,o)::rest => do
    match ← fastProbe code labels pc ((g,o)::rest) with
    | some (is,k) =>
      let v := is.map (Line.ins none)
      let (ls,qs) ← collectLines code labels fuel (pc+k) (n+v.length) (((g,o)::rest).drop k)
      pure (v ++ ls, List.replicate k n ++ qs)
    | none =>
      let v := emit g o
      let (ls,qs) ← collectLines code labels fuel (pc+1) (n+v.length) rest
      pure (v ++ ls, n :: qs)

private def combine (out : Array Line) (pos : Array ℕ) (r : Except String (List Line × List ℕ)) :
    Except String (List Line × Array ℕ) :=
  r.bind fun t => pure (out.toList ++ t.1, (pos.toList ++ t.2).toArray)

set_option maxHeartbeats 1600000
private theorem collect_eq (code : Array Stm) (labels : Labels) (fuel : List ℕ)
    (pc : ℕ) (out : Array Line) (pos : Array ℕ) (xs : List Stm) (h : code.toList.drop pc = xs) :
    finish (forIn fuel (out,pos,pc) (stepLine code labels)) =
      combine out pos (collectLines code labels fuel pc out.size xs) := by
  induction fuel generalizing pc xs out pos with
  | nil => simp [finish, collectLines, combine, Except.bind, Pure.pure, Except.pure]
  | cons a fuel ih =>
    have first : code[pc]? = xs[0]? := by rw [← h, List.getElem?_drop, Array.getElem?_toList, Nat.add_zero]
    rw [List.forIn_cons]
    cases xs with
    | nil =>
      simp [stepLine, first, collectLines, finish, combine, Except.bind, Pure.pure, Except.pure]
      rfl
    | cons v rest =>
      obtain ⟨g,o⟩ := v
      simp only [stepLine,first,List.getElem?_cons_zero,collectLines]
      rw [← probe_eq _ _ _ _ h]
      cases hp : probe code labels pc with
      | error e => rfl
      | ok a =>
        cases a with
        | none =>
          have hd : code.toList.drop (pc+1) = rest := by rw [← List.drop_drop, h]; rfl
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [ih _ _ _ _ hd]
          simp only [combine, Array.size_append, List.size_toArray, Array.toList_append,
            Array.toList_push, List.append_assoc]
          cases collectLines code labels fuel (pc+1) (out.size + (emit g o).length) rest <;> rfl
        | some p =>
          obtain ⟨is,k⟩ := p
          have hd : code.toList.drop (pc+k) = ((g,o)::rest).drop k := by rw [← List.drop_drop, h]
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [ih _ _ _ _ hd]
          simp only [combine, Array.size_append, List.size_toArray, Array.toList_append,
            List.append_assoc]
          cases collectLines code labels fuel (pc+k) (out.size + (is.map (Line.ins none)).length)
            (((g,o)::rest).drop k) <;> rfl

def linear (code : Array Stm) (labels : List (String × ℕ)) : Except String (List Line × Array ℕ) :=
  combine #[] #[] (collectLines code labels (List.range' 0 code.size) 0 0 code.toList)

theorem linear_eq : bodyLines = linear := by
  funext code labels
  rw [lines_eq]
  have hr : ([:code.size] : Std.Legacy.Range).size = code.size := by
    simp [Std.Legacy.Range.size]
  unfold lines forRange
  rw [hr]
  exact collect_eq code labels (List.range' 0 code.size) 0 #[] #[] code.toList rfl

end PtxSym.Normalize
