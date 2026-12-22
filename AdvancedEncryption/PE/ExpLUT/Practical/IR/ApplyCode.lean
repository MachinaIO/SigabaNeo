import PE.ExpLUT.Practical.IR.BatchCode

/-! Word-level in-place factor application with the physical visit order and both failure exits. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true


/-- All scaled diagonal coefficients have already been written
into the lower triangle. Each dot product retains its initial
value through every intermediate addition. -/
def accumulateFrom (v : C) (term : Nat → Program C) : Nat → Program C
  | 0 => .ret v
  | k+1 => seq (accumulateFrom v term k) fun x => seq (term k) (component .plus x)

theorem from_eq (term : Nat → Program C) (k : Nat) :
    accumulateFrom czero term k = accumulate term k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [accumulate,accumulateFrom,ih]

theorem from_congr {f g : Nat → Program C} {n : Nat} (v : C)
    (h : ∀ k < n, f k = g k) : accumulateFrom v f n = accumulateFrom v g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [accumulateFrom,accumulateFrom,ih (fun i hi => h i (by omega)),h n (by omega)]

structure Application where
  rows : Nat
  cols : Nat
  scale : Factors
  trap : Matrix
  lower : Matrix

namespace Application
variable (s : Application)

def width := s.rows+s.cols

/-- The position map is an involution, visiting top rows in
descending order and bottom rows in ascending order. -/
def position (k : Nat) := if k < s.rows then s.rows-1-k else k

theorem twice (k : Nat) : s.position (s.position k) = k := by
  simp only [position]; split <;> first | omega | split <;> omega

theorem range (k : Nat) (hk : k < s.width) : s.position k < s.width := by
  unfold position width at *
  split <;> omega

def crossTerm (x : Matrix) (i : Nat) :=
  accumulate (fun k => product (s.trap (i*s.cols+k)) (x (s.rows+k))) s.cols

def top (x : Matrix) (i : Nat) :=
  seq (s.crossTerm x i) fun z =>
  seq (LDL.scale .times z s.scale.cross) fun v =>
    accumulateFrom v (fun k => product (s.lower (i*s.rows+k)) (x k)) (i+1)

def entry (x : Matrix) (i : Nat) :=
  if i < s.rows then s.top x i else LDL.scale .times (x i) s.scale.bottom

def result (x : Matrix) (i : Nat) := value (s.entry x i)

def Ready (x : Matrix) := ∀ i < s.width, (s.result x i).valid = true

/-- The invalid top entry is discarded. The bottom loop tests the
flag after writing, as in applySlot. -/
def step (addr : Nat → Nat) (k : Nat) (m : Matrix) : Program State :=
  let i := s.position k
  seq (s.entry (m ∘ addr) i) fun z =>
    if i < s.rows ∧ z.valid = false then .ret ⟨m,false⟩
    else .ret (write m (addr i) z)

def inPlace (addr : Nat → Nat) (m : Matrix) :=
  loop (s.step addr) s.width 0 ⟨m,true⟩

/-- The next dot product can only read the as-yet-unmodified suffix
in visit order. -/
theorem reads {x y : Matrix} {i : Nat} (hi : i < s.width)
    (h : ∀ k < s.width, s.position i ≤ s.position k → x k = y k) :
    s.entry x i = s.entry y i := by
  unfold entry
  split
  next a =>
    have e : s.crossTerm x i = s.crossTerm y i := by
      unfold crossTerm
      rw [← from_eq,← from_eq]
      apply from_congr
      intro k hk
      rw [h (s.rows+k) (by unfold width; omega) (by unfold position; split <;> split <;> omega)]
    rw [top,top,e]
    apply congrArg
    funext z
    apply congrArg
    funext v
    apply from_congr
    intro k hk
    rw [h k (by omega) (by unfold position; split <;> split <;> omega)]
  rw [h i hi (Nat.le_refl _)]

end Application

end ExpLUT.LDL
