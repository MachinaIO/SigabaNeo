import ExpLUT.Dispatch

namespace ExpLUT
open Lachesis Lachesis.Front

/-- Symbolic execution of straight-line integer code. Leaves retain the
    exact register or byte displacement, including repeated table reads. -/
inductive Formula where
  | input (r : Nat)
  | lit (n : Nat)
  | field (k : Int)
  | bin (o : AluOp) (a b : Formula)
  | tri (o : AluOp) (a b c : Formula)
  deriving DecidableEq, Repr

namespace Formula
abbrev File := Nat → Formula

def eval (table : Int → Nat) (w : TailCmd.Words) : Formula → Nat
  | input r => w r
  | lit n => n
  | field k => table k
  | bin o a b => o.apply [eval table w a,eval table w b]
  | tri o a b c => o.apply [eval table w a,eval table w b,eval table w c]

def op (o : AluOp) : List Formula → Formula
  | [a,b] => bin o a b
  | [a,b,c] => tri o a b c
  | _ => lit 0

def supported : TailCmd → Bool
  | .load .. => true
  | .alu _ _ xs => xs.length == 2 || xs.length == 3

def operand (f : File) : Src Reg → Formula
  | .reg r => f r
  | .imm n => lit n
  | _ => lit 0

def instruction (f : File) : TailCmd → Formula
  | .load _ off => field off
  | .alu _ o xs => op o (xs.map (operand f))

def lookup : List (Nat × Formula) → File
  | [], r => input r
  | (d,v)::fs, r => if r = d then v else lookup fs r

def step (f : List (Nat × Formula)) (c : TailCmd) :=
  (c.dest, instruction (lookup f) c) :: f

def result (t : DecodeTail) := lookup (t.commands.foldl step []) t.bit

private theorem simulate (table : Int → Nat) (w : TailCmd.Words)
    (f : List (Nat × Formula)) (cs : List TailCmd) (ok : cs.all supported = true) :
    eval table w ∘ lookup (cs.foldl step f) = cs.foldl (TailCmd.update table) (eval table w ∘ lookup f) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp only [List.foldl_cons, ih _ ok.2]
    congr 1
    funext r
    simp only [Function.comp_apply, step, lookup, TailCmd.update]
    split
    · cases c with
      | load => rfl
      | alu d o xs =>
        have h : eval table w ∘ operand (lookup f) = TailCmd.read (eval table w ∘ lookup f) := by
          funext a
          cases a <;> rfl
        rw [instruction,TailCmd.value,← h,← List.map_map]
        have hs := ok.1
        simp [supported] at hs
        generalize he : List.map (operand (lookup f)) xs = ys
        have hl : ys.length = 2 ∨ ys.length = 3 := by simpa [← he] using hs
        match ys with
        | [a,b] | [a,b,c] => rfl
        | [] | [_] | _::_::_::_::_ => simp at hl
    · rfl

end Formula
open Formula

theorem Formula.eval_result (table : Int → Nat) (w : TailCmd.Words) (t : DecodeTail)
    (ok : t.commands.all supported = true) :
    (t.commands.foldl (TailCmd.update table) w) t.bit = (result t).eval table w :=
  (congrFun (simulate table w [] t.commands ok) t.bit).symm

namespace Formula

def modulus (i : Nat) := field (8*i : Nat)
def coefficient (i : Nat) := input (24 + 113*i)
def inverseOffset (L i j : Nat) : Int := ↑(1072*L + 16*(2*L*i+j) : Nat)

def reduceWord (x q : Formula) :=
  op (.sub 64) [x, op .selp [lit 0, q, op (.setp .lt 64 false) [x,q]]]

def double (i : Nat) := reduceWord (op (.shl 64) [coefficient i,lit 1]) (modulus i)

def negative (x d : Formula) :=
  op (.setp .gt 64 false) [x,op (.shr 64 false) [d,lit 1]]

def dropTower (L i j : Nat) (x r : Formula) :=
  let q := modulus j
  let d := modulus i
  let off := inverseOffset L i j
  let u := reduceWord (op (.sub 64) [op (.add 64) [x,q],op (.rem 64 false) [r,q]]) q
  let v := op .selp [op (.rem 64 false) [d,q],lit 0,negative r d]
  let y := reduceWord (op (.add 64) [u,v]) q
  let h := op (.mulHi 64 false) [y,field (off+8)]
  reduceWord (op (.sub 64) [op (.mulLo 64) [y,field off],op (.mulLo 64) [h,q]]) q

def mask (x d : Formula) := op .selp [lit (2^32-1),lit 0,negative x d]

def carry (prev x d : Formula) :=
  op .selp [prev,mask x d,op (.setp .eq 64 true) [x,lit 0]]

/-- The compiler omits the zero test on the least significant digit. -/
def signs (L : Nat) : List Nat → File → Option Formula → Formula
  | [], _, prev => prev.getD (lit 0)
  | i :: is, v, prev =>
    let next := match prev with
      | none => mask (v i) (modulus i)
      | some p => carry p (v i) (modulus i)
    signs L is (fun j => dropTower L i j (v j) (v i)) (some next)

def predicate (x : Formula) := op (.setp .eq 32 false) [op (.and 32) [x,lit 1],lit 1]

def decision (L : Nat) :=
  let sign := fun v => predicate (signs L (List.range L) v none)
  op (.xor 1) [sign coefficient,sign double]

/-- Share common subexpressions before comparing the two DAGs. The logical
    operation is structural equality, including all immediate operands. -/
def matchesDecision (L : Nat) (t : DecodeTail) : Bool :=
  let (a,b) := ShareCommon.shareCommon' (result t,decision L)
  t.commands.all supported && @decide (a = b) (withPtrEqDecEq a b fun _ => inferInstance)

end Formula

theorem Formula.matchesDecision_sound {L : Nat} {t : DecodeTail} (h : matchesDecision L t = true) :
    t.commands.all supported = true ∧ result t = decision L := by
  unfold matchesDecision at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨ok, eq⟩ := h
  exact ⟨ok, @of_decide_eq_true _ (withPtrEqDecEq (result t) (decision L) fun _ => inferInstance) eq⟩

#print axioms Formula.eval_result
#print axioms Formula.matchesDecision_sound
end ExpLUT
