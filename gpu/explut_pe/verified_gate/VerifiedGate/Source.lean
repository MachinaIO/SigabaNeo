import VerifiedGate.Binding
import VerifiedGate.Reservations
import VerifiedGate.Concrete

/-! Exact finite executions and joint output law starting at the PTX source. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical AdvancedEncryption.ExpLUT.Practical.CoinLoader Cslib
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

noncomputable section

/-- Semantics of a kernel chosen by name from the PTX source. Neither
the code array nor the layout is provided externally. -/
def fromText (text : String) (a : Address) (p : Packet) : Outcomes Nat := fun y =>
  ∃ d, decodeKernelText text (some "explut_gate") = .ok d ∧
    ∃ runs, ((launch a p).prog d).Complete runs ∧ ((launch a p).prog d).Runs runs ∧
    ∃ (E : Type) (X : Executions a p E),
      ((launch a p).prog d).Executes runs X ∧ X.Admitted ∧ Last X y

theorem from_source (a : Address) : fromText source a = executeAt a := by
  funext p y
  apply propext
  simp only [fromText,decoded,Except.ok.injEq]
  constructor
  · rintro ⟨d,rfl,h⟩
    exact h
  · exact fun h => ⟨kernel,rfl,h⟩

theorem source_packet (a : Address) {p : Packet} (hp : p.Valid) :
    (∃ d, decodeKernelText source (some "explut_gate") = .ok d ∧
       (launch a p).Admits d ∧ ((launch a p).prog d).Safe) ∧
    ∀ y, fromText source a p y ↔ y = p.answer := by
  rw [from_source]
  exact ⟨⟨kernel,decoded,admits hp a,safe a hp⟩,produces_iff a hp⟩

/-- Every input and tape has exactly the finite transcript in the
four-stage pipeline of executions of the *parsed* source. -/
theorem source_execution {p : Params} {C : Core p}
    (G : Correctness.Gates C) (w : Core.Wiring) (hw : w.Valid C)
    (a : Address) (tape : List Bool) (ht : tape.length = C.tapeLength)
    (z : _root_.ExpLUT.Transcript) :
    pipeline (fromText source a) (bundle G) w.inputs (C.coins tape) z ↔
      z = Core.record (C.transcript w tape) := by
  rw [from_source]
  exact exact_execution G w hw a tape ht z

theorem source_joint {p : Params} {C : Core p} {s k e : Nat}
    (h : Entropy.Words C s k e) (G : Correctness.Gates C) (w : Core.Wiring)
    (hw : w.Valid C) (a : Address)
    (out : ByteArray → Option _root_.ExpLUT.Transcript)
    (ho : ∀ b, Entropy.process (fromText source a) (Entropy.budget C) (bundle G) w.inputs b (out b)) :
    (Entropy.ideal ((s+k+e)*8)).map out = (C.tmJoint w).map (some ∘ Core.record) := by
  rw [from_source] at ho
  exact h.joint G w hw a out ho

#print axioms source_packet
#print axioms source_execution
#print axioms source_joint
end

end VerifiedGate
