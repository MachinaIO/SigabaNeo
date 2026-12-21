import ExpLUT.DigitLoop

/-! A trace bound uniform in the signs of all sixteen digits. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
namespace Digit
open Switch (unroll clearAt)

private theorem count {f : Nat → List Access} (i n k : Nat)
    (bound : ∀ i, (f i).length ≤ k) : (unroll f i n).length ≤ n*k := by
  induction n generalizing i with
  | zero => simp [unroll]
  | succ n ih =>
    rw [unroll,List.length_append,Nat.succ_mul]
    have := bound i
    have := ih (i+1)
    omega

end Digit
open Digit
open Switch (unroll clearAt)

theorem digit_length {p : Lane} (shape : p.L = 4 ∨ p.L = 7) :
    p.trace.length ≤ 21 + 289*p.L := by
  have len : ∀ j, (p.roundAt j).length ≤ 65 := by
    intro j
    unfold Lane.roundAt
    rcases shape with h|h <;> rw [h] <;> exact le_rfl
  have each (z : Nat) : (p.coeffAt z).length ≤ 1+2*p.L := by
    rw [Lane.coeffAt,List.length_cons]
    have h := Digit.count (f := p.writeDigit z) 0 p.L 2 (by
      intro j; unfold Lane.writeDigit; split <;> simp)
    omega
  simp only [Lane.trace,Lane.final,List.length_append,List.length_cons,Lane.args,List.length_nil]
  have h1 := Digit.count (f := p.roundAt) 0 p.L 65 len
  have h2 := Digit.count (f := p.coeffAt) 0 16 (1+2*p.L) each
  have h3 := Digit.count (f := clearAt) 0 (Digit.words p.L) 1 (fun _ => le_rfl)
  have h4 := Digit.count (f := p.moveIn) 0 (Digit.words p.L) 1 (fun _ => le_rfl)
  have h5 := Digit.count (f := p.moveOut) 0 (Digit.words p.L) 1 (fun _ => le_rfl)
  have h6 := Digit.count (f := p.readAt) 0 (Digit.words p.L) 1 (fun _ => le_rfl)
  have h7 := Digit.count (f := p.storeAt) 0 (Digit.words p.L) 1 (fun _ => le_rfl)
  have eq : Digit.words p.L = 32*p.L := rfl
  omega

#print axioms digit_length
end ExpLUT
