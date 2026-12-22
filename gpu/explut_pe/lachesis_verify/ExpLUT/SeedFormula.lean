import ExpLUT.ReduceSuccess

/-! Integer specification for the four centered drops and modular sum of all 24 frequency products. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)


def Column.quotient (p : Column) (z : Int) : Nat → Int
  | 0 => z
  | n+1 => nearest (p.modulus (7-n)) (p.quotient z n)

def accumulated (a : Nat → Column) (j i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (accumulated a j i k + (((a k).work.line j).a.forward i * (a k).digitY j i) % (a k).q j) % (a k).q j

end Projection
open Projection

theorem projection_integer {p : Column} {i : Nat} {z : Int}
    (ok : p.Good) (initial : ∀ j < 8, (p.value i 0 j : Int) = z % p.modulus j)
    (odd : ∀ d, 4 ≤ d → d < 8 → Odd (p.modulus d))
    (inv : ∀ d, 4 ≤ d → d < 8 → ∀ j < d, p.modulus d * p.inv d j ≡ 1 [MOD p.modulus j])
    (n : Nat) (hn : n ≤ 4) (j : Nat) (hj : j < 8-n) :
    (p.value i n j : Int) = p.quotient z n % p.modulus j := by
  induction n generalizing j with
  | zero => exact initial _ hj
  | succ n ih =>
    have low := ih (by omega) j (by omega)
    have high := ih (by omega) (7-n) (by omega)
    have small := ok.q j (by omega)
    have step := projection_nearest (projection_value ok i n (j := j) (by omega))
      (projection_value ok i n (j := 7-n) (by omega))
      ((ok.q _ (by omega)).2.trans (by decide : 2^31<B)) (by unfold B; omega)
      (ok.div (7-n) (by omega) j (by omega)) (odd _ (by omega) (by omega))
      (by rw [low]; exact Int.mod_modEq _ _) high (inv _ (by omega) (by omega) _ (by omega))
    rw [Column.value,step,Column.quotient,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]

theorem reduction_formula {a : Nat → Column} (seq : Sequence a)
    (zero : (a 0).acc = fun _ _ => 0) (j i : Nat) :
    (a 23).work.next.acc j i = accumulated a j i 24 := by
  have partials (k : Nat) (hk : k<24) : (a k).acc j i = accumulated a j i k := by
    induction k with
    | zero => rw [zero]; rfl
    | succ k ih =>
      rw [seq.next _ (by omega),accumulated,← ih (by omega)]
      rfl
  rw [accumulated,← partials 23 (by decide)]
  rfl

open Replay LachesisReplayLink

theorem mul_four_sum {a : Nat → Column} {h : Heap} {m : Bytes} {f : Replay.Frame} {fuel : Nat}
    (seq : Sequence a) (data : ∀ j < 24, Projection.Data (a j) (snapshot h m))
    (old : (a 0).acc = fun _ _ => 0) (fresh : Fresh m) (room : CoveredBytes h (a 23).base (Switch.bytes (a 23).L))
    (matched : ((a 0).env h).code.drop 39 = start4)
    (entry : f.pc = 39) (start : (a 0).Entry (f.view ((a 0).env h))) (budget : 9600000 ≤ fuel) :
    ∃ n u, Checked.drive ((a 0).accept h) ((a 0).env h) ((a 0).init h) ((a 0).env h).code.toArray fuel f m =
        some ⟨u,n⟩ ∧ u.pc = ((a 0).env h).code.length ∧ Fresh n ∧
        snapshot h n = ({ (a 0).toLane with acc := fun j i => accumulated a j i 24 } : MulTail.Lane).result (snapshot h m) := by
  obtain ⟨n,u,run,exit,fr,image⟩ := seed_success seq data old fresh room matched entry start budget
  have lane (k : Nat) (hk : k < 24) :
      (a k).toLane = { (a 0).toLane with acc := (a k).acc } := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [seq.next k (by omega)]
      change { (a k).toLane with acc := (a k).work.next.acc } = _
      rw [ih (by omega)]
  have eq : (a 23).work.next = { (a 0).toLane with acc := fun j i => accumulated a j i 24 } := by
    have sum : (a 23).work.next.acc = fun j i => accumulated a j i 24 :=
      funext fun j => funext (reduction_formula seq old j)
    change { (a 23).toLane with acc := (a 23).work.next.acc } = _
    rw [lane 23 (by decide),sum]
  rw [eq] at image
  exact ⟨n,u,run,exit,fr,image⟩

#print axioms mul_four_sum
#print axioms projection_integer
#print axioms reduction_formula
end ExpLUT
