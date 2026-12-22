import SigabaNeoStd.Machines.FromPolyTime
import Mathlib.Tactic.DeriveFintype

/-! A deterministic, fixed-control assembler for Boolean straight-line
programs. The source omits *every* destination, the entire input reader,
and the three primitive gate opcodes of each binary operation. A single
work tape holds the next free address in unary. -/
namespace ExpLUTSaved.Uniform.Assembler
open Cslib Turing Turing.MultiTapeTM SigabaNeo
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

inductive Op where
  | start | copy | check | load | combine | save | guard | emit
  deriving DecidableEq

instance : Fintype Op := ⟨{.start,.copy,.check,.load,.combine,.save,.guard,.emit},
  by intro k; cases k <;> simp⟩

def Op.code : Op → Fin 8
  | .start => 0 | .copy => 1 | .check => 2 | .load => 3
  | .combine => 4 | .save => 5 | .guard => 6 | .emit => 7

def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]
def Op.tag (k : Op) := unary k.code.val

inductive Q where
  | coins | budget | inputs | more | outputs
  | tag (k : Op) (remaining : Fin 8)
  | fields (k : Op) (remaining : Fin 7)
  | address (k : Op)
  | left (k : Op) | right (k : Op)
  deriving DecidableEq, Fintype

def beginOp (k : Op) : Q := .tag k k.code

def next : Op → Q
  | .start | .copy => .inputs
  | .check | .save => .more
  | .load => beginOp .combine
  | .combine => beginOp .save
  | .guard | .emit => .outputs

def tick (q : Option Q) (o : Option Bool := none) (i : SignType := 0)
    (m : SignType := 0) (push : Bool := false) : Action 1 Bool Q :=
  ⟨i,fun _ => (if push then some (some true) else none,m),o,q⟩

def afterTag (k : Op) : Action 1 Bool Q :=
  match k with
  | .start => tick (some .inputs) (some false)
  | .copy | .check | .save => tick (some (.left k)) (some false) 0 (-1)
  | .combine => tick (some (.fields k 6)) (some false)
  | .load | .guard | .emit => tick (some (.fields k 2)) (some false)

def tr (q : Q) (b h : Option Bool) : Action 1 Bool Q :=
  match q with
  | .coins =>
    if b.getD false then tick (some .coins) b 1 1 true else tick (some .budget) b 1
  | .budget => tick (some (if b.getD false then .budget else beginOp .start)) b 1
  | .inputs => tick (some (beginOp (if b.getD false then .copy else .check))) none 1
  | .more => tick (some (beginOp (if b.getD false then .load else .guard))) none 1
  | .outputs => tick (if b.getD false then some (beginOp .emit) else none) none 1
  | .tag k i =>
    if h : i.val = 0 then afterTag k
    else tick (some (.tag k ⟨i.val-1,by omega⟩)) (some true)
  | .fields k i =>
    if h : i.val = 0 then tick (some (.address k))
    else tick (some (.fields k ⟨i.val-1,by omega⟩)) b 1
  | .address k => tick (some (if b.getD false then .address k else next k)) b 1
  | .left k =>
    if h.isSome then tick (some (.left k)) (some true) 0 (-1)
    else tick (some (.right k)) (some false) 0 1
  | .right k =>
    if h.isSome then tick (some (.right k)) none 0 1
    else tick (some (next k)) none 0 1 true

def tm : MultiTapeTM 1 Bool Q := ofTr .coins fun q b w => tr q b (w 0)

def marks (z : ℕ) (p : ℤ) : Option Bool :=
  if 0 ≤ p ∧ p < z then some true else none

def cfg (x : List Bool) (q : Option Q) (j z : ℕ) (p : ℤ) (out : List Bool) : Cfg 1 Bool Q x :=
  ⟨q,⟨min (j+1) (x.length+1),by omega⟩,fun _ => marks z,fun _ => p,out⟩

/-- A local execution on a segment, valid after any already consumed
prefix and with any unread suffix and previous output. -/
def Run (q : Q) (z : ℕ) (p : ℤ) (a : List Bool) (r : Option Q) (w : ℕ) (l : ℤ)
    (b : List Bool) (t : ℕ) : Prop :=
  ∀ (x tail out : List Bool) (j : ℕ), x.drop j = a ++ tail →
  tm.runFrom (cfg x (some q) j z p out) t =
    cfg x r (j+a.length) w l (out++b)

abbrev Block (q : Q) (z : ℕ) (a : List Bool) (r : Option Q) (w : ℕ)
    (b : List Bool) (t : ℕ) := Run q z z a r w w b t

variable {q r : Q} {s : Option Q} {z w y t u : ℕ} {p l i : ℤ} {a b c d : List Bool}

theorem Run.seq (g : Run q z p a (some r) w l b t) (k : Run r w l c s y i d u) :
    Run q z p (a++c) s y i (b++d) (t+u) := by
  intro x tail out j e
  rw [List.append_assoc] at e
  have h : x.drop (j+a.length) = c++tail := by rw [←List.drop_drop,e,List.drop_left]
  rw [runFrom,Nat.add_comm t,Function.iterate_add_apply,←runFrom,←runFrom,g x _ _ _ e,
    k x _ _ _ h,List.length_append,Nat.add_assoc,List.append_assoc]

theorem Run.skip (q : Q) (z : ℕ) (p : ℤ) : Run q z p [] (some q) z p [] 0 := by
  intro x tail out j _
  simp [runFrom]

private theorem fetch {x : List Bool} {j : ℕ} {v : Bool} {tail out : List Bool}
    (e : x.drop j = v :: tail) :
    (cfg x (some q) j z p out).inputSymbol = some v := by
  have h : j < x.length := by
    have := congrArg List.length e
    simp only [List.length_drop,List.length_cons] at this
    omega
  rw [inputSymbolInner j (by simp [cfg]; omega) h]
  have f := congrArg List.head? e
  simpa [List.head?_drop,List.getElem?_eq_getElem h] using f

private theorem push {z : ℕ} : Function.update (marks z) (z : ℤ) (some true) = marks (z+1) := by
  funext j
  by_cases h : j = z
  · subst j; simp [marks]
  · rw [Function.update_of_ne h]
    unfold marks
    split <;> split <;> first | rfl | omega

theorem Run.read (v : Bool) (o : Option Bool)
    (e : tr q (some v) (marks z p) = tick s o 1) :
    Run q z p [v] s z p o.toList 1 := by
  intro x tail out j h
  rw [runFrom,Function.iterate_one,step_of_state rfl,fetch h]
  simp only [tm,tr_ofTr,Cfg.workTapeSymbols,cfg,e]
  apply Cfg.ext <;> try rfl
  · apply Fin.ext
    simp [tick,Action.apply,moveInputPos]; split <;> simp <;> omega
  · simp [tick,Action.apply]

theorem Run.stay (o : Option Bool) (dir : SignType)
    (e : ∀ v, tr q v (marks z p) = tick s o 0 dir) :
    Run q z p [] s z (p+(dir.cast : ℤ)) o.toList 1 := by
  intro x tail out j _
  rw [runFrom,Function.iterate_one,step_of_state rfl]
  simp only [tm,tr_ofTr,Cfg.workTapeSymbols,cfg,e]
  apply Cfg.ext <;> simp [tick,Action.apply]

theorem Run.pushBit (v : Bool) (o : Option Bool)
    (e : tr q (some v) (marks z z) = tick s o 1 1 true) :
    Block q z [v] s (z+1) o.toList 1 := by
  intro x tail out j h
  rw [runFrom,Function.iterate_one,step_of_state rfl,fetch h]
  simp only [tm,tr_ofTr,Cfg.workTapeSymbols,cfg,e]
  apply Cfg.ext <;> try rfl
  · apply Fin.ext
    simp [tick,Action.apply,moveInputPos]; split <;> simp <;> omega
  · simp [tick,Action.apply,push]

theorem Run.grow (e : ∀ v, tr q v (marks z z) = tick s none 0 1 true) :
    Block q z [] s (z+1) [] 1 := by
  intro x tail out j _
  rw [runFrom,Function.iterate_one,step_of_state rfl]
  simp only [tm,tr_ofTr,Cfg.workTapeSymbols,cfg,e]
  apply Cfg.ext <;> simp [tick,Action.apply,push]

end ExpLUTSaved.Uniform.Assembler
