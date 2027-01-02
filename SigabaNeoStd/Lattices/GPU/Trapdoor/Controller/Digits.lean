import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Accumulator
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.InitDigits
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Advance

/-! # The first digit expansion and every subsequent carry pass -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

def initDigits (s : Shape) (u : Buffers) (B : Bank) :=
  u.save (Digits.updated s (Bank.memory B) (Digits.Init.value s (vectorData s B)))

def recovery (s : Shape) (B : Bank) : Digits.Advance.Source :=
  fun i j z => Bank.array B 3 (Digits.Advance.fromRight s z) 4 (Digits.atIndex s i j)

def advance (s : Shape) (u : Buffers) (B : Bank) :=
  u.save (Digits.updated s (Bank.memory B) (Digits.Advance.value s (recovery s B)))

theorem digit_out (h : Setup s .sample u) :
    Digits.Output s (u.base 3+s.drawBytes) (u.heap B) :=
  ⟨lower h le_rfl,upper h le_rfl⟩

theorem digit_in (h : Setup s .sample u) :
    Digits.Advance.Input s (u.base 3+s.drawBytes) (u.heap B) := by
  constructor
  · simpa only [Digits.Advance.fromRight,Bool.false_eq_true,ite_false,ite_true,Shape.left,show 4*2 = 8 from rfl,Nat.mul_assoc] using
      limb (B:=B) h (z:=2) (by decide) le_rfl
  · simpa only [Digits.Advance.fromRight,Bool.false_eq_true,ite_false,ite_true,Shape.left,show 4*3 = 12 from rfl,Nat.mul_assoc] using
      limb (B:=B) h (z:=3) (by decide) le_rfl

theorem init_run (h : Setup s .sample u)
    (fit : (Digits.Init.descriptor s (u.base 3) (u.base 3+s.drawBytes)).Fits SampleOp.sizes)
    (B : Bank) :
    Step u SampleOp.artifact (Digits.Init.descriptor s (u.base 3) (u.base 3+s.drawBytes))
      B (initDigits s u B) := by
  let P := Digits.Init.prog s (u.base 3) (u.base 3+s.drawBytes) (u.heap B)
  have ready := SampleOp.ready fit (h.valid.placed B)
  have start : u.Initial B P.init :=
    Buffers.initial (ℓ:=Digits.Init.call s (u.base 3) (u.base 3+s.drawBytes) (u.heap B)) rfl _
  have run := Digits.Init.run h.shape (h.valid.placed B) (digit_out h) ready.admitted
    (vector h) (read_vector start)
  exact Step.of_total ready run start.copies.scatter

theorem advance_run (h : Setup s .sample u)
    (fit : (Digits.Advance.descriptor s (u.base 3+s.drawBytes)).Fits SampleOp.sizes)
    (B : Bank) :
    Step u SampleOp.artifact (Digits.Advance.descriptor s (u.base 3+s.drawBytes))
      B (advance s u B) := by
  let P := Digits.Advance.prog s (u.base 3+s.drawBytes) (u.heap B)
  have ready := SampleOp.ready fit (h.valid.placed B)
  have start : u.Initial B P.init :=
    Buffers.initial (ℓ:=Digits.Advance.call s (u.base 3+s.drawBytes) (u.heap B)) rfl _
  have run := Digits.Advance.run (f:=recovery s B) h.shape (h.valid.placed B) (digit_out h)
    (digit_in h) ready.admitted (fun _ _ _ _ _ => start.word (k:=3) (by decide) _ _)
  exact Step.of_total ready run start.copies.scatter

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample
