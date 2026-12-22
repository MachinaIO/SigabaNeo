import PE.ExpLUT.Practical.IR.SlotFlags

/-! One computation of the Q64.64 primitive, the first-quadrant power sequence and all exact rotations. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true


def one := Q.integer 1
def half := Q.raw (2^63) false false
def realOne := C.mk one zero

def halfStep (x : Q) : Program Q :=
  .call .times x half fun u => .call .root u zero Program.ret

def bisect (z : C) : Program C :=
  .call .plus one z.re fun x => seq (halfStep x) fun a =>
  .call .minus one z.re fun y => seq (halfStep y) fun b => .ret ⟨a,b⟩

def primitive : Nat → Program C
  | 0 => .ret ⟨zero,one⟩
  | d+1 => seq (primitive d) bisect

def rot (z : C) : Nat → C
  | 0 => z
  | k+1 => ⟨(rot z k).im.negate,(rot z k).re⟩

def power (u : C) : Nat → C
  | 0 => realOne
  | k+1 => value (product (power u k) u)

/-- The first quadrant executes one product per additional entry.
Further quadrants are exact quarter turns without a second product. -/
def quadrant (u : C) : Nat → Program (C × Matrix)
  | 0 => .ret (realOne,put (fun _ => czero) 0 realOne)
  | k+1 => seq (quadrant u k) fun a => seq (product a.1 u) fun z =>
      .ret (z,put a.2 (k+1) z)

theorem quadrant_value (u : C) (k : Nat) :
    (value (quadrant u k)).1 = power u k ∧
    ∀ i ≤ k, (value (quadrant u k)).2 i = power u i := by
  induction k with
  | zero =>
    refine ⟨rfl,?_⟩
    intro i hi; obtain rfl := Nat.eq_zero_of_le_zero hi; rfl
  | succ k ih =>
    rw [quadrant,value_seq,ih.1,value_seq,value]
    refine ⟨rfl,?_⟩
    intro i hi
    dsimp only
    rcases Nat.lt_or_eq_of_le hi with lt|rfl
    · rw [put,ite_eq_right (Nat.ne_of_lt lt)]
      exact ih.2 i (Nat.le_of_lt_succ lt)
    rw [put,ite_eq_left rfl]
    rfl

def table (n d : Nat) : Program Matrix :=
  seq (primitive d) fun u => seq (quadrant u (n/2-1)) fun a =>
    .ret fun i => rot (a.2 (i%(n/2))) (i/(n/2))

theorem table_value {n : Nat} (hn : 2 ≤ n) (d i : Nat) :
    value (table n d) i =
      rot (power (value (primitive d)) (i%(n/2))) (i/(n/2)) := by
  have hi := Nat.mod_lt i (show 0 < n/2 by omega)
  rw [table,value_seq,value_seq,value]
  rw [(quadrant_value _ _).2 _ (by omega)]

end ExpLUT.LDL
