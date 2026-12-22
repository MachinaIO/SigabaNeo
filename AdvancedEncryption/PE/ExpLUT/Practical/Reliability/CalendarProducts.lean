import PE.ExpLUT.Practical.Reliability.CalendarCorrection
import PE.ExpLUT.Practical.Reliability.CalendarCipherColumns

/-! Slot automorphisms and the terminal CRT sign comparison from the inverse transform. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open PackedRing
set_option maxRecDepth 3500

abbrev One (X : Memory) (v : PolyQ) := Spec X v
abbrev Many {k : ℕ} (X : Memory) (v : Fin k → PolyQ) := Family X v

def contraction {k : ℕ} (e : ℕ) (x y : Fin k → PolyQ) : PolyQ :=
  ∑ j, negacyclicMul (rotate e (x j)) (y j)

theorem rotate_zero (x : PolyQ) : rotate 0 x = x := by
  rw [rotate,Correctness.group_zero calendar_algOK]
  have h := congrArg Negacyclic.coeffs (aut_one (Negacyclic.ofCoeffs x))
  simp only [aut,Negacyclic.coeffs_ofCoeffs] at h
  exact h

theorem rotated (e : ℕ) (x : PolyQ) : autoRef false e x = rotate e x := by
  cases e with
  | zero => exact (rotate_zero x).symm
  | succ e => rfl

theorem contraction_zero {k : ℕ} (x y : Fin k → PolyQ) :
    contraction 0 x y = ∑ j, negacyclicMul (x j) (y j) := by simp only [contraction,rotate_zero]

variable {X Y Z : Memory} {x z : PolyQ} {k : ℕ} {u v : Fin k → PolyQ}

theorem subtract_rotated (e : ℕ) (hz : One Z z) (hx : One X x) :
    One (op false true e Z X) (z-rotate e x) := by
  have h := op_eq false true e (fun _ => hz) hx
  rw [rotated] at h
  simp [updateRef] at h
  exact h

theorem fresh_rotated (e : ℕ) (hx : One X x) :
    One (op true false e clear X) (rotate e x) := by
  rw [← rotated];exact copy_eq e hx

theorem dot_eq (neg : Bool) (e : ℕ) (hk : k ≤ 295)
    (hz : One Z z) (hx : Many X u) (hy : Many Y v) :
    One (mac false neg e k Z X Y)
      (if neg then z - contraction e u v else z + contraction e u v) := by
  have h := mac_eq false neg e hk (fun _ => hz) hx hy
  simp only [rotated] at h
  simp [updateRef] at h
  exact h

theorem minus_dot (e : ℕ) (hk : k ≤ 295) (hz : One Z z) (hx : Many X u) (hy : Many Y v) :
    One (mac false true e k Z X Y) (z - contraction e u v) :=
  dot_eq true e hk hz hx hy

theorem plus_dot (e : ℕ) (hk : k ≤ 295) (hz : One Z z) (hx : Many X u) (hy : Many Y v) :
    One (mac false false e k Z X Y) (z + contraction e u v) :=
  dot_eq false e hk hz hx hy

theorem delta (hx : Many X u) (hy : Many Y v) :
    Many (op false true 0 X Y) (fun i => u i - v i) := by
  intro i
  rw [op,← unary_eq]
  have h := op_slots (big := false) (old := X) (x := Y) (p := i.val) (A := v i)
    (C := u i) false true 0 (fun _ => hx i) (hy i)
  simp [updateRef,autoRef] at h
  exact h

theorem slots_many (a : Fin k → PolyQ) : Many (slots false a) a := slots_eq false a
theorem single_one (a : PolyQ) : One (single false a) a := single_eq false a

def testBit (X : Memory) :=
  let a := twoPass false true X
  PackedRing.decode (fun m => PackedRing.read false a 0 m 0)

theorem read_bit (hx : One X x) :
    testBit X = decodeBit calendar_fits.hn (Negacyclic.ofCoeffs x) :=
  (Spectrum.launch hx).decode

#print axioms dot_eq
#print axioms read_bit
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
