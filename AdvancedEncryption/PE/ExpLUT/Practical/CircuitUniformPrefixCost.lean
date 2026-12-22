import PE.ExpLUT.Practical.CircuitUniformSimulation
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Virtual
open Turing.MultiTapeTM
variable {S : Type} {k n d : ℕ}
variable (p : List Bool) {x : List Bool}

variable (tm : MultiTapeTM k Bool S) [Finite S]

def states (q m : ℕ) := q*(m+2) + (q+1)*((m+2)*2)
theorem states_eq : (machine p tm n).states = states (Nat.card S) p.length := by
  change Nat.card (State p S) = _
  simp [State,Pos,states,Nat.card_sum,Nat.card_prod]

theorem description :
    (machine p tm n).descLen =
      6 * states (Nat.card S) p.length * 3^k *
        (4 + 4*k + Nat.size (states (Nat.card S) p.length)) := by
  rw [Machine.descLen,states_eq]
  change 6 * _ * 3^k * 3^(0:ℕ) * Machine.entryBits k _ 0 = _
  simp [Machine.entryBits]

local notation "cn" => PolyCost.const
variable {P : ℕ → List Bool} {N : ℕ → ℕ} {e : ℕ}
  (a : PolyCost (fun i => (P i).length) d) (b : PolyCost N e)

include a in
theorem stateBound : PolyCost (fun i => (machine (P i) tm (N i)).states) d := by
  simp only [states_eq]
  have v := a.add (cn 2)
  exact (((cn (Nat.card S)).mul v).add ((cn (Nat.card S+1)).mul (v.mul (cn 2)))).weaken (by simp)

include a in
theorem descBound : PolyCost (fun i => (machine (P i) tm (N i)).descLen) (2*d) := by
  have s := stateBound tm (N := N) a
  have z := (((cn 6).mul s).mul (cn (3^k))).mul ((cn (4+4*k)).add s)
  apply (z.weaken (b := 2*d) (by simp; omega)).mono
  intro i
  rw [description,states_eq]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.size_le_self _) _)

include a b in
theorem costBound : PolyCost (fun i => (machine (P i) tm (N i)).cost) (max e (2*d)) :=
  (((cn 2).mul b).add (descBound tm (N := N) a)).weaken (by simp)

end Virtual
end ExpLUTSaved.Uniform
