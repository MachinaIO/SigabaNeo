import ExpLUT.MulMemory
import ExpLUT.MulRank

/-! Exact memory costs from the reduction-loop fall-through to the exit. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulTail
open ProductNTT
open Switch (Tower unroll Gives)


private theorem size {f : Nat → List Access} (i n k : Nat)
    (len : ∀ i, (f i).length = k) : (unroll f i n).length = n*k := by
  induction n generalizing i with
  | zero => simp [unroll]
  | succ n ih =>
    rw [unroll,List.length_append,Nat.succ_mul,len,ih,Nat.add_comm]

end MulTail
open MulTail
open Switch (words unroll)

theorem mul_length {p : Lane} (shape : p.L = 4 ∨ p.L = 7) :
    p.trace.length = if p.L=4 then 780 else 1141 := by
  have len : ∀ j, (p.round j).length = 67 := by
    intro j
    unfold Lane.round
    rcases shape with h|h <;> rw [h] <;> rfl
  simp only [Lane.trace,List.length_append,
    MulTail.size (f := Switch.clearAt) 0 (words p.L) 1 (fun _ => rfl),
    MulTail.size (f := p.round) 0 p.L 67 len,
    MulTail.size (f := p.grabAt) 0 (words p.L) 1 (fun _ => rfl),
    MulTail.size (f := p.storeAt) 0 (words p.L) 1 (fun _ => rfl)]
  rcases shape with h|h <;> rw [Lane.initAt,h] <;> rfl

#print axioms mul_length
end ExpLUT
