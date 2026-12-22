import ExpLUT.InitRingTerm

/-! Symbolic execution has no heap or concrete input values. This
simulation also accounts for the merged data-dependent load branches. -/

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

deriving instance Hashable for Bank

structure Graph where
  r : Std.HashMap Nat T := {}
  localMem : Std.HashMap Nat T := {}
  global : Std.HashMap (Bank × Nat) T := {}

namespace Graph

def reg (s : Graph) (i : Nat) := s.r.getD i (.reg i)
def tmp (s : Graph) (k : Nat) := s.localMem.getD k (.temp k)
def word (s : Graph) (b : Bank) (k : Nat) := s.global.getD (b,k) (.cell b k)
def set (s : Graph) (d : Nat) (t : T) := {s with r := s.r.insert d t}
def save (s : Graph) (k : Nat) (t : T) := {s with localMem := s.localMem.insert k t}
def write (s : Graph) (b : Bank) (k : Nat) (t : T) := {s with global := s.global.insert (b,k) t}
def operand (s : Graph) : Src Reg → T
  | .reg i => s.reg i
  | .imm n => .lit n
  | _ => .lit 0

def skip (s : Graph) (flag d : Nat) (b : Bank) (k : Nat) (sub : Option Nat) :=
  let f := s.reg flag
  let w := s.word b k
  let y := s.set d (.op .selp [s.reg d,w,f])
  match sub with
  | none => y
  | some e => y.set e (.op .selp [s.reg e,.op (.sub 64) [w,s.reg e],f])

def exec (s : Graph) : Act → Graph
  | .nop => s
  | .param d b => s.set d (.base b)
  | .alu a d xs => s.set d (.make a (xs.map s.operand))
  | .read d b k => s.set d (s.word b k)
  | .write d b k => s.write b k (s.reg d).cut
  | .narrow d b k none => s.set d (.low (s.word b k))
  | .narrow d b k (some e) => (s.set d (.low (s.word b k))).set e (.high (s.word b k))
  | .load d k => s.set d (s.tmp k)
  | .save d k none => s.save k (s.reg d).cut
  | .save d k (some e) => s.save k (.pair (s.reg d) (s.reg e))
  | .dual d e k => (s.save k (s.reg d).cut).save (k+8) (s.reg e).cut
  | .skip f d b k u => s.skip f d b k u

end Graph

structure Models (e : Env) (s : Graph) (x : Data) : Prop where
  reg : ∀ i, T.val e (s.reg i) = x.reg i
  tmp : ∀ k, T.val e (s.tmp k) = x.temp k
  word : ∀ b k, T.val e (s.word b k) = x.words b k

namespace Models
variable {s : Graph} {e : Env} {x : Data}

theorem begin_run (h : Small e.z) : Models e {} e.z := by
  constructor
  · intro i; simp [Graph.reg,T.val,T.run]
  · intro k; simp [Graph.tmp,T.val,T.run]
  · intro b k; simp [Graph.word,T.val,T.run,Nat.mod_eq_of_lt (h b k)]

theorem set (h : Models e s x) (d : Nat) (t : T) {v : Nat} (eq : T.val e t = v) :
    Models e (s.set d t) (x.putReg d v) := by
  refine ⟨?_,h.tmp,h.word⟩
  intro j
  by_cases he : j = d
  · subst j; simp [Graph.reg,Graph.set,Arithmetic.same,eq]
  rw [Arithmetic.prev _ _ _ _ he]
  simpa [Graph.reg,Graph.set,Std.HashMap.getD_insert,Ne.symm he] using h.reg j

theorem keep (h : Models e s x) (d : Nat) (t : T) (eq : T.val e t = x.reg d) :
    Models e (s.set d t) x := by
  refine ⟨?_,h.tmp,h.word⟩
  intro j
  have hh := (h.set d t eq).reg j
  by_cases e' : j = d
  · subst j; rwa [Arithmetic.same] at hh
  rwa [Arithmetic.prev _ _ _ _ e'] at hh

theorem save (h : Models e s x) (k : Nat) (t : T) {v : Nat} (eq : T.val e t = v) :
    Models e (s.save k t) (x.save k v) := by
  refine ⟨h.reg,?_,h.word⟩
  intro j
  by_cases he : j = k
  · subst j; simp [Graph.tmp,Graph.save,Data.save,eq]
  simpa [Graph.tmp,Graph.save,Std.HashMap.getD_insert,Data.save,he,Ne.symm he] using h.tmp j

theorem write (h : Models e s x) (b : Bank) (k : Nat) (t : T) {v : Nat} (eq : T.val e t = v) :
    Models e (s.write b k t) (x.write b k v) := by
  refine ⟨h.reg,h.tmp,?_⟩
  intro a j
  simp only [Graph.word,Graph.write,Std.HashMap.getD_insert,beq_iff_eq,Prod.mk.injEq,
    Data.write,changeWord]
  split
  next hg => obtain ⟨rfl,rfl⟩ := hg; simpa using eq
  next hg => rw [ite_eq_right (by grind : ¬(a = b ∧ j = k))];exact h.word a j

theorem operands (h : Models e s x) (xs : List (Src Reg)) :
    (xs.map s.operand).map (T.val e) = inputs x.r xs := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  cases a <;> first | rfl | exact h.reg _

theorem skip (h : Models e s x) (f d : Nat) (b : Bank) (k : Nat) (u : Option Nat) :
    Models e (s.skip f d b k u) (x.exec e.p (.skip f d b k u)) := by
  by_cases hz : x.reg f = 0
  · have hd : T.val e (.op .selp [s.reg d,s.word b k,s.reg f]) = x.words b k := by
      simp only [T.val_op,List.map_cons,List.map_nil,h.reg,h.word,AluOp.apply,hz,ite_true]
    cases u with
    | none => simp only [Data.exec,hz,ite_true,Graph.skip]; exact h.set d _ hd
    | some i =>
      simp only [Data.exec,hz,ite_true,Graph.skip]
      apply (h.set d _ hd).set
      simp only [T.val_op,List.map_cons,List.map_nil,h.reg,h.word,AluOp.apply,hz,ite_true]
  have hd : T.val e (.op .selp [s.reg d,s.word b k,s.reg f]) = x.reg d := by
    simp only [T.val_op,List.map_cons,List.map_nil,h.reg,AluOp.apply,ite_eq_right hz]
  cases u with
  | none => simp only [Data.exec,ite_eq_right hz,Graph.skip]; exact h.keep d _ hd
  | some i =>
    simp only [Data.exec,ite_eq_right hz,Graph.skip]
    apply (h.keep d _ hd).keep
    simp only [T.val_op,List.map_cons,List.map_nil,h.reg,AluOp.apply,ite_eq_right hz]

theorem exec (h : Models e s x) (a : Act) : Models e (s.exec a) (x.exec e.p a) := by
  cases a with
  | nop => exact h
  | param d b => exact h.set d (.base b) rfl
  | alu a d xs => exact h.set d _ ((T.make_ok e a (xs.map s.operand)).trans
      (congrArg a.apply (h.operands xs)))
  | read d b k => exact h.set d _ (h.word b k)
  | write d b k => exact h.write b k _ ((T.cut_ok _ _).trans (congrArg (·%B) (h.reg d)))
  | narrow d b k u =>
    have hl : T.val e (.low (s.word b k)) = x.words b k % 2^32 :=
      congrArg (·%2^32) (h.word b k)
    cases u with
    | none => exact h.set d _ hl
    | some i => exact (h.set d _ hl).set i (.high (s.word b k)) (congrArg (·/2^32) (h.word b k))
  | load d k => exact h.set d _ (h.tmp k)
  | save d k u =>
    cases u with
    | none => exact h.save k _ ((T.cut_ok _ _).trans (congrArg (·%B) (h.reg d)))
    | some i => exact h.save k _ ((T.pair_ok _ _ _).trans (congrArg₂ pack32 (h.reg d) (h.reg i)))
  | dual d i k =>
    exact (h.save k _ ((T.cut_ok _ _).trans (congrArg (·%B) (h.reg d)))).save
      (k+8) _ ((T.cut_ok _ _).trans (congrArg (·%B) (h.reg i)))
  | skip f d b k u => exact h.skip f d b k u

end Models
end ExpLUT.InitPTX.Ring
