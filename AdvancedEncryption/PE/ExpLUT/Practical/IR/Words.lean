import PE.ExpLUT.Practical.IR.Bundle

/-! Names and a checked stack machine for the textual graph format. -/
namespace ExpLUTIR
set_option autoImplicit false

def Op.spelling : Op → String
  | .trap => "trap"
  | .left => "left"
  | .lift => "lift"
  | .message => "message"
  | .initial => "initial"
  | .helpers => "helpers"
  | .top => "top"
  | .compact => "compact"
  | .publicKey => "publicKey"
  | .admission => "admission"
  | .evalPK => "evalPK"
  | .extension => "extension"
  | .targets => "targets"
  | .samplePre => "samplePre"
  | .cutoff => "cutoff"
  | .ternary => "ternary"
  | .errA => "errA"
  | .errMsg => "errMsg"
  | .errInit => "errInit"
  | .errH => "errH"
  | .errTop => "errTop"
  | .errCompact => "errCompact"
  | .encrypt => "encrypt"
  | .companion => "companion"
  | .evalCT => "evalCT"
  | .extendCT => "extendCT"
  | .inner => "inner"
  | .decode => "decode"

def operation : String → Option Op
  | "trap" => some .trap
  | "left" => some .left
  | "lift" => some .lift
  | "message" => some .message
  | "initial" => some .initial
  | "helpers" => some .helpers
  | "top" => some .top
  | "compact" => some .compact
  | "publicKey" => some .publicKey
  | "admission" => some .admission
  | "evalPK" => some .evalPK
  | "extension" => some .extension
  | "targets" => some .targets
  | "samplePre" => some .samplePre
  | "cutoff" => some .cutoff
  | "ternary" => some .ternary
  | "errA" => some .errA
  | "errMsg" => some .errMsg
  | "errInit" => some .errInit
  | "errH" => some .errH
  | "errTop" => some .errTop
  | "errCompact" => some .errCompact
  | "encrypt" => some .encrypt
  | "companion" => some .companion
  | "evalCT" => some .evalCT
  | "extendCT" => some .extendCT
  | "inner" => some .inner
  | "decode" => some .decode
  | _ => none

theorem operation_name (op : Op) : operation op.spelling = some op := by
  cases op <;> decide

theorem keyword (op : Op) : op.spelling ≠ "return" := by
  cases op <;> decide

/-- A postfix expression refers to handles by distance. The newest
value is at offset zero. Pairs pop the right operand first. -/
def Arg.words : Arg → List String
  | .unit => ["unit"]
  | .read n => ["ref",n.repr]
  | .pair a b => a.words ++ b.words ++ ["pair"]
  | .fst a => a.words ++ ["fst"]
  | .snd a => a.words ++ ["snd"]

def stack : List String → List Arg → Option (List Arg)
  | [], s => some s
  | "unit" :: w, s => stack w (.unit :: s)
  | "ref" :: n :: w, s => do stack w (.read (← n.toNat?) :: s)
  | "fst" :: w, a :: s => stack w (.fst a :: s)
  | "snd" :: w, a :: s => stack w (.snd a :: s)
  | "pair" :: w, b :: a :: s => stack w (.pair a b :: s)
  | _, _ => none

theorem Arg.pop (x : Arg) (s : List Arg) (suffix : List String) :
    stack (x.words ++ suffix) s = stack suffix (x :: s) := by
  induction x generalizing s suffix with
  | unit => rfl
  | read n =>
    simp only [words,List.cons_append,List.nil_append,stack,Nat.toNat?_repr]
    rfl
  | pair a b ha hb =>
    rw [words,List.append_assoc,List.append_assoc,ha,hb]
    rfl
  | fst a ih | snd a ih =>
    rw [words,List.append_assoc,ih]
    rfl

def argument (words : List String) : Option Arg := do
  let [x] ← stack words [] | none
  return x

theorem Arg.parse (x : Arg) : argument x.words = some x := by
  have h := x.pop [] []
  rw [List.append_nil] at h
  rw [argument,h]
  rfl

end ExpLUTIR
