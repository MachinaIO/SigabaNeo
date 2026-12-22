import PE.ExpLUT.Practical.IR.FactorCode

/-! Lower the direct Fourier embedding and the lower Gram triangle to
the same scalar instruction set. Data and the public shape are separate. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def czero : C := ⟨zero,zero⟩

def Q.integer (z : Int) : Q := checked (z * (radix : Int)) false

def product (x y : C) : Program C :=
  .call .times x.re y.re fun rr =>
  .call .times x.im y.im fun ii =>
  .call .minus rr ii fun re =>
  .call .times x.re y.im fun ri =>
  .call .times x.im y.re fun ir =>
  .call .plus ri ir fun im => .ret ⟨re,im⟩

def component (op : Op) (x y : C) : Program C :=
  .call op x.re y.re fun re =>
  .call op x.im y.im fun im => .ret ⟨re,im⟩

/-- Always execute all terms of the dot product. A sticky flag on a
scalar must survive until the first explicit check in the LDL pass. -/
def accumulate (term : Nat → Program C) : Nat → Program C
  | 0 => .ret czero
  | k+1 => seq (accumulate term k) fun x => seq (term k) (component .plus x)

theorem accumulate_value (term : Nat → Program C) (len : Nat) :
    value (accumulate term len) = (List.range len).foldl
      (fun x i => value (component .plus x (value (term i)))) czero := by
  induction len with
  | zero => rfl
  | succ k ih =>
    rw [accumulate,List.range_succ,List.foldl_append,value_seq,ih,value_seq]
    rfl

/-- A parallel column of disjoint writes. The Boolean mask selects
exactly the addressed triangle. Masked elements issue no instruction. -/
def tabulate (mask : Nat → Bool) (term : Nat → Program C) (init : Matrix) :
    Nat → Program Matrix
  | 0 => .ret init
  | k+1 => seq (tabulate mask term init k) fun a =>
    if mask k then seq (term k) fun x => .ret (put a k x) else .ret a

theorem tabulate_value (mask : Nat → Bool) (term : Nat → Program C) (init : Matrix)
    (len j : Nat) :
    value (tabulate mask term init len) j =
      if j < len ∧ mask j then value (term j) else init j := by
  induction len with
  | zero => simp [tabulate,value]
  | succ k ih =>
    rw [tabulate,value_seq]
    by_cases h : j = k
    · subst j
      cases hm : mask k <;> simp [value_seq,value,put,ih,hm]
    · have lt : j < k+1 ↔ j < k := by omega
      cases hm : mask k <;> simp [value_seq,value,put,ih,h,lt]

/-- One frequency. All trap coefficients use signed integers. Entries
of the input matrix are stored by row with the tower index innermost. -/
structure Slot where
  rows : Nat
  cols : Nat
  length : Nat
  frequency : Nat
  inputs : Nat → Int
  roots : Matrix
  diagonal : Q
  alpha : Q

def Slot.phase (s : Slot) (k : Nat) := ((2*s.frequency+1)*k) % (2*s.length)

def Slot.transform (s : Slot) (a : Nat) :=
  accumulate (fun k => scale .times (s.roots (s.phase k))
    (Q.integer (s.inputs (a*s.length+k)))) s.length

def Slot.forward (s : Slot) :=
  tabulate (fun _ => true) s.transform (fun _ => czero) (s.rows*s.cols)

def Slot.dot (s : Slot) (t : Matrix) (i j : Nat) :=
  accumulate (fun k => product (t (i*s.cols+k)) (t (j*s.cols+k)).conj) s.cols

def Slot.entry (s : Slot) (t : Matrix) (i j : Nat) :=
  seq (s.dot t i j) fun gram =>
  seq (scale .times gram s.alpha) fun z =>
  component .minus ⟨if i = j then s.diagonal else zero,zero⟩ z

def Slot.matrix (s : Slot) (t init : Matrix) :=
  tabulate (fun a => decide (a%s.rows ≤ a/s.rows))
    (fun a => s.entry t (a/s.rows) (a%s.rows)) init (s.rows*s.rows)

theorem Slot.flat (s : Slot) {i j : Nat} (hi : i < s.rows) (hj : j < s.rows) :
    i*s.rows+j < s.rows*s.rows ∧ (i*s.rows+j)/s.rows = i ∧ (i*s.rows+j)%s.rows = j := by
  have le := Nat.mul_le_mul_right s.rows hi
  rw [Nat.succ_mul] at le
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

theorem Slot.forward_value (s : Slot) {a : Nat} (ha : a < s.rows*s.cols) :
    value s.forward a = value (s.transform a) := by
  rw [forward,tabulate_value,ite_eq_left ⟨ha,rfl⟩]

theorem Slot.matrix_value (s : Slot) (t init : Matrix) {i j : Nat}
    (hi : i < s.rows) (hj : j < s.rows) :
    value (s.matrix t init) (i*s.rows+j) =
      if j ≤ i then value (s.entry t i j) else init (i*s.rows+j) := by
  obtain ⟨b,x,y⟩ := s.flat hi hj
  simp only [matrix,tabulate_value,b,x,y,decide_eq_true_eq,true_and]

end ExpLUT.LDL
