import ExpLUT.DenseChecked

/-! Backward register masks and determinate ALU operands for the dense PTX schedules. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

/-- A binary mask stores a finite set of register numbers. -/
def bit (d : Reg) : Nat := 2^d

def mask : List Reg → Nat
  | [] => 0
  | d :: ds => bit d ||| mask ds

def operand : Src Reg → Nat
  | .reg r | .disp r .. => bit r
  | _ => 0

def inputs : List (Src Reg) → Nat
  | [] => 0
  | a :: xs => operand a ||| inputs xs

def predicate : Guard Reg → Nat
  | none => 0
  | some (d, _) => bit d

def covers (haveBits need : Nat) : Bool := haveBits &&& need == need

def minus (a b : Nat) : Nat := a ^^^ (a &&& b)

def Has (s : S) (d : Reg) : Prop := ∃ v, s.regs d = some v

def Good (s : S) (bits : Nat) : Prop := ∀ r, bits.testBit r → Has s r

variable {s : S} {a b : Nat} {r d : Reg}

theorem Good.weaken (h : Good s a) (inc : covers a b) : Good s b := by
  intro r hr
  have eq : a &&& b = b := eq_of_beq inc
  have he := congrArg (fun n => Nat.testBit n r) eq
  exact h r (by simpa [Nat.testBit_and, hr] using he)

theorem Good.or : Good s (a ||| b) ↔ Good s a ∧ Good s b := by
  simp only [Good, Nat.testBit_or, Bool.or_eq_true]
  grind

theorem Good.single : Good s (bit r) ↔ Has s r := by
  simp [Good, bit, Nat.testBit_two_pow]

theorem Good.zero (s : S) : Good s 0 := by simp [Good]

theorem Good.advance (h : Good s a) : Good s.adv a := h

theorem Good.write (h : Good s a) (d : Reg) (v : Nat) :
    Good (s.set d v) (a ||| bit d) := by
  intro r hr
  by_cases hd : r = d
  · exact ⟨v, by simp [TState.set, hd]⟩
  · obtain ⟨x, hx⟩ := h r (by simpa [Nat.testBit_or, bit, Nat.testBit_two_pow, Ne.symm hd] using hr)
    exact ⟨x, by simp [TState.set, hd, hx]⟩

def load (s : S) (ds : List Reg) (cs : List (Val × Nat)) : S :=
  (ds.zip cs).foldl (fun t x => t.set x.1 x.2.2) s

theorem Good.loaded (h : Good s a) (ds : List Reg) (cs : List (Val × Nat))
    (hc : cs.length = ds.length) : Good (load s ds cs) (a ||| mask ds) := by
  induction ds generalizing s a cs with
  | nil => simpa [mask, load] using h
  | cons d ds ih =>
    cases cs with
    | nil => simp at hc
    | cons c cs =>
      rw [mask, ← Nat.or_assoc]
      exact ih (h.write d c.2) cs (by simpa using hc)

theorem Good.val (e : E) {x : Src Reg} (h : Good s (operand x)) :
    ∃ v, s.val e x = some v := by
  cases x with
  | imm v => exact ⟨_, rfl⟩
  | shared v => exact ⟨_, rfl⟩
  | reg r => exact Good.single.mp h
  | disp r w k =>
    obtain ⟨v,hv⟩ := (Good.single (s := s) (r := r)).mp h
    exact ⟨ofInt w (v+k), by simp [TState.val, hv]⟩

theorem Good.eval (e : E) {g : Guard Reg} (h : Good s (predicate g)) :
    ∃ b, g.eval e s = some b := by
  cases g with
  | none => exact ⟨true, rfl⟩
  | some g =>
    obtain ⟨v,hv⟩ := (Good.single (s := s) (r := g.1)).mp h
    exact ⟨(v != 0) == g.2, by simp [Guard.eval, TState.val, hv]⟩

theorem Good.values (e : E) {xs : List (Src Reg)} (h : Good s (inputs xs)) :
    ∃ vs, xs.mapM (s.val e) = some vs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    rw [inputs, Good.or] at h
    obtain ⟨v,hv⟩ := Good.val e h.1
    obtain ⟨vs,hs⟩ := ih h.2
    exact ⟨v :: vs, by simp [hv, hs]⟩

/-- Integer operations whose results are determined independently of the source values. -/
def always : AluOp → Bool
  | .mov | .add _ | .sub _ | .mulLo _ | .madLo _ | .mulHi .. | .mulWide ..
  | .and _ | .or _ | .xor _ | .shl _ | .shr .. | .max .. | .min .. | .selp
  | .setp .. | .cvt .. | .brev .. | .bfind .. | .not _ => true
  | .neg w => w == 64
  | _ => false

theorem always_total {op : AluOp} (h : always op) (vs : List Nat) :
    op.unspec vs = none := by
  cases op <;> simp only [always, Bool.false_eq_true, beq_iff_eq] at h
  all_goals first | rfl | (subst_vars; rfl)

/-- The division schedules insert 63 bits starting at bit one.
    Restrict the bit-field case to the exact two constant operands. -/
def allowed (op : AluOp) (xs : List (Src Reg)) : Bool :=
  always op || (op == .bfi 64 && xs.drop 2 == [.imm 1, .imm 63])

theorem allowed_total (e : E) {op : AluOp} {xs : List (Src Reg)}
    (h : allowed op xs) (len : xs.length = op.arity) {vs : List Nat}
    (hv : xs.mapM (s.val e) = some vs) : op.unspec vs = none := by
  rcases Bool.or_eq_true_iff.mp h with ha | ha
  · exact always_total ha _
  obtain ⟨rfl,ht⟩ := Bool.and_eq_true_iff.mp ha |>.imp beq_iff_eq.mp beq_iff_eq.mp
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => contradiction
    | cons y xs =>
      change xs = _ at ht
      subst xs
      cases hx : s.val e x <;> cases hy : s.val e y <;>
        simp [hx,hy,show s.val e (.imm 1) = some 1 from rfl,
          show s.val e (.imm 63) = some 63 from rfl] at hv
      subst vs
      rfl

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Good.weaken
#print axioms Flow.Good.or
#print axioms Flow.Good.single
#print axioms Flow.Good.zero
#print axioms Flow.Good.advance
#print axioms Flow.Good.write
#print axioms Flow.Good.loaded
#print axioms Flow.Good.val
#print axioms Flow.Good.eval
#print axioms Flow.Good.values
#print axioms Flow.always_total
#print axioms Flow.allowed_total
end ExpLUT
