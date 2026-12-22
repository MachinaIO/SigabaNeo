import ExpLUT.FlowFactorTable

/-! Concrete control and memory obligations for active peFactor lanes. All addresses are in bytes. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

/-- A production lane with slot number in a single warp. The final inequality
    leaves space for the entire factor-status array in the address space. -/
structure Factor where
  wide : Bool
  base : Nat
  slot : Nat
  align : base % 8 = 0
  room : base + fstatus wide + 16 ≤ 2^64
  active : slot < 16

def inside (n addr first len : Nat) := first ≤ addr ∧ addr+n ≤ first+len

def Factor.own (f : Factor) (a n : Nat) : Prop :=
  inside n a (f.base + ftraps f.wide + f.slot * (48 * frect f.wide)) (48 * frect f.wide) ∨
  inside n a (f.base + flower f.wide + f.slot * (48 * fsquare f.wide)) (48 * fsquare f.wide) ∨
  inside n a (f.base + fstatus f.wide + f.slot) 1

def Factor.input (f : Factor) (a n : Nat) : Prop :=
  (f.base ≤ a ∧ a+n ≤ f.base + ftraps f.wide) ∨
  (f.base + fscale f.wide ≤ a ∧ a+n ≤ f.base + fstatus f.wide)

def stack : Nat := 786432

/-- The 16 private Q64.64 values have stride 24 with 18 populated bytes each.
    No availability is assumed for their padding bytes. -/
def populated (w j : Nat) : Prop := j < w ∧ j % 24 < 18

def Factor.read (f : Factor) (w : Nat) (sp : Win) (k n a : Nat) : Prop :=
  k*n ∣ 16 ∧ a % (k*n) = 0 ∧ match sp with
  | .sp .global => f.input a (k*n) ∨ f.own a (k*n)
  | .sp .local => stack ≤ a ∧ a+k*n ≤ stack+384 ∧
      ∀ j, a ≤ stack+j → stack+j < a+k*n → populated w j
  | _ => False

def Factor.write (f : Factor) (w : Nat) (sp : Win) (k n a w' : Nat) : Prop :=
  k*n ∣ 16 ∧ a % (k*n) = 0 ∧ match sp with
  | .sp .global => f.own a (k*n) ∧ w' = w
  | .sp .local => stack ≤ a ∧ a+k*n ≤ stack+384 ∧
      ∀ j, populated w' j → populated w j ∨ (a ≤ stack+j ∧ stack+j < a+k*n)
  | _ => False

def Factor.port (f : Factor) : Contract where
  arg k a := if k = 8 ∧ a = 262144 then some f.base else
    if k = 4 ∧ a = 524288 then some 16 else none
  read := f.read
  write := f.write

def Factor.cost (f : Factor) := Safe (factorGraph f.wide) f.port

/-- The entry register file consists of ntid.x, ctaid.x and tid.x. -/
def Factor.init (f : Factor) : File
  | 0 => 32
  | 1 => 0
  | 2 => f.slot
  | _ => 0

theorem Factor.base_bound (f : Factor) : f.base + fstatus f.wide + 16 ≤ 18446744073709551616 :=
  f.room

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Factor.base_bound
end ExpLUT
