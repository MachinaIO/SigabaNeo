import ExpLUT.FlowFacts

/-! An executable checker for cyclic thread code. Its input is the actual decoded instruction list. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

/-- Exactly the PTX forms in the non-atomic dense sampling kernels. -/
inductive Line
  | stop
  | jump (g : Guard Reg) (j : Nat)
  | alu (op : AluOp) (d : Reg) (xs : List (Src Reg))
  | ld (sp : Win) (k : Nat) (ds : List Reg) (a : Src Reg)
  | st (sp : Win) (k : Nat) (a : Src Reg) (xs : List (Src Reg))
  deriving Repr

abbrev Ins := Guard Reg × Instr Reg

def Line.ptx : Line → Ins
  | .stop => (none,.exit)
  | .jump g j => (g,.bra j)
  | .alu op d xs => (none,.alu op d xs)
  | .ld sp k ds a => (none,.ld .weak sp k ds a)
  | .st sp k a xs => (none,.st .weak sp k a xs)

def parse : Ins → Option Line
  | (none,.exit) => some .stop
  | (g,.bra pc) => some (.jump g pc)
  | (none,.alu op d xs) => some (.alu op d xs)
  | (none,.ld .weak sp k ds a) => some (.ld sp k ds a)
  | (none,.st .weak sp k a xs) => some (.st sp k a xs)
  | _ => none

theorem parsed {ix : Ins} {line : Line} (h : parse ix = some line) : ix = line.ptx := by
  unfold parse at h
  split at h <;> cases h <;> rfl

/-- A right-to-left pass proposes register requirements. The checker below
    is independent of how many sweeps a solver needs on cyclic code. -/
abbrev Table := Array Nat

def need (a : Table) (i : Nat) : Nat := a[i]?.getD 0

def forceWrites (rs : Facts) (i : Nat) (d : Reg) (op : AluOp) (xs : List (Src Reg)) : Nat :=
  mask (rs.filterMap fun r =>
    if r.on (i+1) && r.key == d && r.witness != d && !emits rs i r op xs then
      some r.witness else none)

def demand (rs : Facts) (a : Table) (i : Nat) : Line → Nat
  | .stop => 0
  | .jump none j => need a j
  | .jump g j => predicate g ||| need a j ||| minus (need a (i+1)) (gift rs i g)
  | .alu op d xs => inputs xs ||| forceWrites rs i d op xs ||| minus (need a (i+1)) (bit d)
  | .ld _ _ ds x => operand x ||| minus (need a (i+1)) (mask ds)
  | .st _ _ x xs => operand x ||| inputs xs ||| need a (i+1)

def infer (rs : Facts) (ls : List Line) (rounds : Nat) : Table := Id.run do
  let order := ls.zipIdx.reverse
  let mut a := Array.replicate ls.length 0
  for _ in [:rounds] do
    let mut dirty := false
    for (l,i) in order do
      let v := demand rs a i l
      if need a i != v then
        dirty := true
        a := a.setIfInBounds i v
    if !dirty then break
  return a

def edge (a : Table) (x j : Nat) : Bool := j < a.size && covers x (need a j)

def carry (rs : Facts) (a : Table) (i x j : Nat) : Bool :=
  inheritOK rs i j && edge a x j

def lineOK (rs : Facts) (a : Table) (i : Nat) : Line → Bool
  | .stop => true
  | .jump g j => covers (need a i) (predicate g) &&
      carry rs a i (need a i) j &&
      (g.isNone || carry rs a i (need a i ||| gift rs i g) (i+1))
  | .alu op d xs => xs.length == op.arity && allowed op xs &&
      covers (need a i) (inputs xs) && assignOK rs i (need a i) d op xs &&
      edge a (need a i ||| bit d) (i+1)
  | .ld _ _ ds x => covers (need a i) (operand x) && loadOK rs ds &&
      carry rs a i (need a i ||| mask ds) (i+1)
  | .st _ _ x xs => covers (need a i) (operand x ||| inputs xs) &&
      carry rs a i (need a i) (i+1)

structure Plan where
  facts : Facts
  rows : List Line
  live : Table

def Plan.check (p : Plan) : Bool :=
  p.live.size == p.rows.length && 0 < p.live.size &&
    p.rows.zipIdx.all fun t => lineOK p.facts p.live t.2 t.1

def Plan.code (p : Plan) : Code := p.rows.map Line.ptx

theorem Plan.checked {p : Plan} (h : p.check) {i : Nat} {l : Line}
    (hl : p.rows[i]? = some l) : lineOK p.facts p.live i l := by
  have mem : (l,i) ∈ p.rows.zipIdx :=
    List.mem_of_getElem? (i := i) (by rw [List.getElem?_zipIdx, hl]; simp)
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ mem

/-- Success of the checker also establishes membership in the decoded code.
    The proposed masks and the dataflow solver are untrusted. -/
def certify (rs : Facts) (code : Code) (rounds := 16) : Option Plan := do
  let ls ← code.mapM parse
  let plan : Plan := ⟨rs,ls,infer rs ls rounds⟩
  guard plan.check
  return plan

theorem parsed_list {code : Code} {ls : List Line} (h : code.mapM parse = some ls) :
    code = ls.map Line.ptx := by
  induction code generalizing ls with
  | nil => simp at h; simp [← h]
  | cons x xs ih =>
    cases hx : parse x <;> cases hxs : xs.mapM parse <;> simp [hx,hxs] at h
    subst ls
    rw [List.map_cons, ← parsed hx, ← ih hxs]

theorem certify_sound {rs : Facts} {code : Code} {rounds : Nat} {p : Plan}
    (h : certify rs code rounds = some p) :
    p.check ∧ p.code = code ∧ p.facts = rs := by
  cases hs : code.mapM parse with
  | none => simp [certify,hs] at h
  | some ls =>
    let q : Plan := ⟨rs,ls,infer rs ls rounds⟩
    by_cases hq : q.check
    · have he : q = p := by simpa [certify,hs,guard,show (⟨rs,ls,infer rs ls rounds⟩ : Plan).check = true from hq,q] using h
      subst p
      exact ⟨hq,(parsed_list hs).symm,rfl⟩
    · simp [certify,hs,guard,show ¬(⟨rs,ls,infer rs ls rounds⟩ : Plan).check from hq] at h

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.parsed
#print axioms Flow.Plan.checked
#print axioms Flow.parsed_list
#print axioms Flow.certify_sound
end ExpLUT
