import SigabaNeoStd.Circuit.Staged.Transcript
import SigabaNeoStd.Circuit.Unsigned.Interface
import SigabaNeoStd.Circuit.Unsigned.Lookup

/-! Logical interface for a framed step. A balanced Boolean circuit is a
finite witness for the signal at each input length. It is not a device
schedule. Device programs must implement the signal independently, including
on malformed frames, and never receive this lookup as an input. -/
namespace SigabaNeo.Circuit.Staged
open Fixed Fixed.Unsigned
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Signal
variable {n : Nat} (f : BitVec (n+1) → Nat)

def width : Nat := (Finset.univ.sup fun i : Fin (2^(n+1)) => f (BitVec.ofFin i)).log2

theorem fits (x : BitVec (n+1)) : f x < 2^(width f+1) :=
  Nat.lt_of_le_of_lt
    (Finset.le_sup (f := fun i : Fin (2^(n+1)) => f (BitVec.ofFin i))
      (Finset.mem_univ x.toFin)) Nat.lt_log2_self

def formula : Word (unary ⟨n+1,Nat.succ_pos _⟩) (width f+1) :=
  Word.muxTree (n+1) (input ⟨n+1,Nat.succ_pos _⟩)
    (fun j => .constant _ (f (BitVec.ofNat (n+1) j)))

theorem formula_bits (x : BitVec (n+1)) :
    (formula f).bits x = BitVec.ofNat (width f+1) (f x) := by
  erw [formula,Word.bits_keyed,Word.bits_constant]
  change BitVec.ofNat _ (f (BitVec.ofNat _ (x.toNat % 2^(n+1)))) = _
  simp [Nat.mod_eq_of_lt x.isLt,BitVec.ofNat_toNat]

def step : Fixed.Subcircuit [padded n] [padded (width f)] where
  circuit := .bind (.circuit (t := padded (width f)) (.word (.wire .here)) (formula f).net)
    (.ret (.cons (.wire .here) .nil))
  body := .basic _
  page := {
    name := "Transcript", identifier := by decide, args := [.a], arity := rfl
    body := .output .s (formula f).term
    valid := rfl
    exact := by
      intro env r
      match env with
      | .cons x .nil => exact (formula f).exact x.data }

theorem run (x : BitVec (n+1)) (r : BitVec (step f).circuit.coins) :
    (step f).circuit.run (.cons ⟨x⟩ .nil) r =
      .cons ⟨BitVec.ofNat (width f+1) (f x)⟩ .nil := by
  change Fixed.Bundle.cons (F := Fixed.Val) (Γ := []) (t := padded (width f)) ⟨(formula f).bits x⟩ .nil = _
  rw [formula_bits]

theorem read (x : BitVec (n+1)) :
    (((step f).circuit.run (.cons ⟨x⟩ .nil) 0).get .here).data.toNat = f x := by
  rw [run]
  exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (fits f x))

end Signal
end SigabaNeo.Circuit.Staged
