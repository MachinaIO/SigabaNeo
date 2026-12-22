import PE.ExpLUT.Practical.CircuitUniformRead
import PE.ExpLUT.Practical.CircuitUniformCounter

/-! Segment contracts with a common charge per consumed symbol. Each source
operation pays for both sweeps of the allocation counter. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Assembler
open Cslib Turing Turing.MultiTapeTM SigabaNeo
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

open ExpLUTSaved.Recipe
variable {q q' : Q} {s : Option Q} {z w y t r m n u : ℕ} {a b c d : List Bool}

def Paid (r : ℕ) (q : Q) (z : ℕ) (a : List Bool) (s : Option Q) (w : ℕ) (b : List Bool) :=
  ∃ t, Block q z a s w b t ∧ t ≤ a.length * (2*r + 50)

theorem Paid.seq (h : Paid r q z a (some q') w b) (e : Paid r q' w c s y d) :
    Paid r q z (a++c) s y (b++d) := by
  obtain ⟨t,g,j⟩ := h
  obtain ⟨u,l,k⟩ := e
  exact ⟨_,g.seq l,by rw [List.length_append,Nat.add_mul]; exact Nat.add_le_add j k⟩

theorem pay (h : Block q z a s w b t) (k : t ≤ 2*r+50) (e : 0 < a.length) :
    Paid r q z a s w b := ⟨_,h,k.trans (Nat.le_mul_of_pos_left _ e)⟩

theorem coins (m z : ℕ) :
    Block .coins z (unary m) (some .budget) (z+m) (unary m) (m+1) := by
  induction m generalizing z with
  | zero => exact Run.read false (some false) rfl
  | succ m ih =>
    have u := Run.pushBit (q := .coins) (s := some .coins) (z := z) true (some true) rfl
    simpa [Block,unary,List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      u.seq (ih (z+1))

theorem budget (r z : ℕ) :
    Block .budget z (unary r) (some .inputs) z (unary r ++ Op.start.tag) (r+2) := by
  induction r with
  | zero =>
    have u := Run.read (q := .budget) (s := some (beginOp .start)) (p := z) (z := z)
      false (some false) rfl
    exact u.seq (enter .start z (s := some .inputs) rfl)
  | succ r ih =>
    have u := Run.read (q := .budget) (s := some .budget) (p := z) (z := z) true (some true) rfl
    simpa [unary,List.replicate_succ,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using u.seq ih

theorem header (hm : m ≤ r) :
    Paid r .coins 0 (unary m ++ unary r) (some .inputs) m
      (unary m ++ unary r ++ Op.start.tag) := by
  have a := coins m 0
  rw [Nat.zero_add] at a
  exact pay ((a.seq (budget r m)).cast rfl (List.append_assoc _ _ _).symm rfl)
    (by omega) (by simp [unary])

theorem inputs (m n : ℕ) (h : m+n ≤ r) :
    Paid r .inputs m (unary n) (some .more) (m+n+1) ((reader r m n).flatMap Cmd.bits) := by
  induction n generalizing m with
  | zero =>
    have a := Run.read (q := .inputs) (s := some (beginOp .check)) (z := m) (p := m) false none rfl
    have b := a.seq (allocate .check m rfl)
    have e := pay (r := r) b (by simp [Op.code]; omega) (by decide)
    simpa [reader,Cmd.bits,index,min_eq_left (by omega : m ≤ r),unary,next] using e
  | succ n ih =>
    have a := Run.read (q := .inputs) (s := some (beginOp .copy)) (z := m) (p := m) true none rfl
    have b := a.seq (allocate .copy m rfl)
    have e := pay (r := r) b (by simp [Op.code]; omega) (by decide)
    have l : m+1+n = m+(n+1) := by omega
    have g := e.seq (ih (m+1) (by omega))
    simpa [reader,Cmd.bits,List.range'_succ,unary,List.replicate_succ,l,
      show index r m = ⟨m,by omega⟩ by exact Fin.ext (min_eq_left (by omega))] using g

@[simp] theorem lit_length (a : Option Bool) : (lit a).length = 2 := by cases a <;> rfl
@[simp] theorem truth_length (f : Table) : (truth f).length = 4 := rfl
@[simp] theorem unary_length (n : ℕ) : (unary n).length = n+1 := by simp [unary]

private theorem small (k : Op) (a : Source r) (z : ℕ)
    (e : afterTag k = tick (some (.fields k 2)) (some false)) :
    Block (beginOp k) z (ref a) (some (next k)) z (k.tag++ref a)
      (k.code.val+2+a.addr.val+3) := by
  have h := operand k z a.addr.val (lit a.literal) (by simp) (by simpa using e)
  simpa only [lit_length,List.append_assoc,ref] using h

private theorem big (a : Source r) (f : Table) (z : ℕ) :
    Block (beginOp .combine) z (rhs a f) (some (beginOp .save)) z (Op.combine.tag++rhs a f)
      (4+6+a.addr.val+3) := by
  have h := operand .combine z a.addr.val (truth f ++ lit a.literal) (by simp)
    (by simp [afterTag])
  simpa only [lit_length,truth_length,List.length_append,List.append_assoc,rhs,next,show Op.combine.code.val = 4 by rfl,Nat.reduceAdd] using h

theorem oneRow (i : Step r) (e : i.dst.val = z) :
    Paid r .more z (row i) (some .more) (z+1) ((triple i).flatMap Cmd.bits) := by
  have a := Run.read (q := .more) (s := some (beginOp .load)) (z := z) (p := z) true none rfl
  have b := ((a.seq (small .load i.a z rfl)).seq (big i.b i.fn z)).seq (allocate .save z rfl)
  have k : 0 < (row i).length := by simp [row]
  refine ⟨_,b.cast (by simp [row]) (by simp [triple,Cmd.bits,e]) rfl,?_⟩
  have h : i.a.addr.val + i.b.addr.val ≤ (row i).length := by simp [row,ref,rhs]; omega
  have h' : (row i).length ≥ 2 := by simp [row,ref]; omega
  rw [Nat.mul_add]
  have w := Nat.le_mul_of_pos_left (2*r) k
  simp only [Op.code,Fin.isValue]
  omega

theorem rows (is : List (Step r)) (z : ℕ)
    (e : is.map (fun i => i.dst.val) = List.range' z is.length) :
    Paid r .more z (is.flatMap row) (some .more) (z+is.length)
      ((is.flatMap triple).flatMap Cmd.bits) := by
  induction is generalizing z with
  | nil => exact ⟨_,Run.skip _ _ _,Nat.zero_le _⟩
  | cons i is ih =>
    rw [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at e
    have v := (oneRow i e.1).seq (ih (z+1) e.2)
    simpa only [List.flatMap_cons,List.flatMap_append,List.length_cons,
      show z+1+is.length = z+(is.length+1) by omega] using v

theorem lastInput (a : Source r) (z : ℕ) :
    Paid r .more z (false :: ref a) (some .outputs) z (Cmd.guard a).bits := by
  have b := Run.read (q := .more) (s := some (beginOp .guard)) (z := z) (p := z) false none rfl
  exact pay (b.seq (small .guard a z rfl)) (by simp [Op.code]; omega) (by simp)

theorem outputs (xs : List (Source r)) (z : ℕ) :
    Paid r .outputs z (xs.flatMap printRef ++ [false]) none z
      ((xs.map Cmd.emit).flatMap Cmd.bits) := by
  induction xs with
  | nil => exact pay (Run.read false none rfl) (by omega) (by simp)
  | cons a xs ih =>
    have b := Run.read (q := .outputs) (s := some (beginOp .emit)) (z := z) (p := z) true none rfl
    have v := pay (r := r) (b.seq (small .emit a z rfl)) (by simp [Op.code]; omega) (by simp)
    simpa [printRef,Cmd.bits] using v.seq ih

end ExpLUTSaved.Uniform.Assembler
