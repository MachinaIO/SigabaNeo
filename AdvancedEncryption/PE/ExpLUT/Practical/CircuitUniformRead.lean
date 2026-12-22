import PE.ExpLUT.Practical.CircuitUniformFormat

/-! A total decoder for the gate stream and a round-trip theorem.
Malformed streams are interpreted with default values and capped indices.
Generated streams never use these defaults. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Assembler
open Cslib Turing Turing.MultiTapeTM SigabaNeo
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

open ExpLUTSaved.Recipe
variable {r : ℕ}

def num : List Bool → ℕ × List Bool
  | [] => (0,[])
  | false::s => (0,s)
  | true::s => let z := num s; (z.1+1,z.2)

@[simp] theorem num_unary (n : ℕ) (t : List Bool) : num (unary n ++ t) = (n,t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : unary (n+1) = true :: unary n := by simp [unary,List.replicate_succ]
    rw [e,List.cons_append,num,ih]

def readRef (r : ℕ) : List Bool → Source r × List Bool
  | p :: v :: s =>
    let z := num s
    (⟨index r z.1, if p then some v else none⟩,z.2)
  | _ => (⟨0,none⟩,[])

@[simp] theorem readRef_ref (a : Source r) (t : List Bool) :
    readRef r (ref a ++ t) = (a,t) := by
  obtain ⟨i,_|b⟩ := a <;> simp [ref,lit,readRef]

def readOp (r : ℕ) (k : ℕ) (s : List Bool) : Cmd r × List Bool :=
  match k with
  | 0 => (.start,s)
  | 1 => let z := num s; (.copy (index r z.1),z.2)
  | 2 => let z := num s; (.check (index r z.1),z.2)
  | 3 => let a := readRef r s; (.load a.1,a.2)
  | 4 => match s with
    | a :: b :: c :: d :: t =>
      let z := readRef r t
      (.combine z.1 ⟨a,b,c,d⟩,z.2)
    | _ => (.start,[])
  | 5 => let z := num s; (.save (index r z.1),z.2)
  | 6 => let a := readRef r s; (.guard a.1,a.2)
  | _ => let a := readRef r s; (.emit a.1,a.2)

def readCmd (r : ℕ) (s : List Bool) : Cmd r × List Bool :=
  let h := num s
  readOp r h.1 h.2

@[simp] theorem readCmd_bits (a : Cmd r) (t : List Bool) :
    readCmd r (a.bits ++ t) = (a,t) := by
  cases a with
  | combine b f =>
    have e : rhs b f = truth f ++ ref b := by simp [rhs,ref]
    simp [Cmd.bits,readCmd,Op.tag,Op.code,readOp,e,truth]
  | _ => simp [Cmd.bits,readCmd,Op.tag,Op.code,readOp]

def readMany (r : ℕ) : ℕ → List Bool → List (Cmd r)
  | 0,_ => []
  | _+1,[] => []
  | n+1,b::s =>
    let a := readCmd r (b::s)
    a.1 :: readMany r n a.2

theorem cmd_nonempty (a : Cmd r) : 0 < a.bits.length := by
  cases a <;> simp [Cmd.bits,Op.tag,unary]

theorem readMany_bits (xs : List (Cmd r)) (fuel : ℕ)
    (h : (xs.flatMap Cmd.bits).length ≤ fuel) :
    readMany r fuel (xs.flatMap Cmd.bits) = xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append] at h
    have p := cmd_nonempty a
    cases fuel with
    | zero => omega
    | succ n =>
      rw [List.flatMap_cons]
      have f := readCmd_bits a (xs.flatMap Cmd.bits)
      cases he : a.bits ++ xs.flatMap Cmd.bits with
      | nil => have := congrArg List.length he; simp only [List.length_append,List.length_nil] at this; omega
      | cons b t =>
        rw [he] at f
        rw [readMany,f]
        exact congrArg (a :: ·) (ih n (by omega))

def decode (s : List Bool) : Dump :=
  let m := num s
  let r := num m.2
  ⟨m.1,r.1,readMany r.1 r.2.length r.2⟩

@[simp] theorem decode_bits (x : Dump) : decode x.bits = x := by
  rw [Dump.bits,List.append_assoc]
  unfold decode
  rw [num_unary]
  dsimp only
  rw [num_unary]
  dsimp only
  rw [readMany_bits _ _ le_rfl]

end ExpLUTSaved.Uniform.Assembler
