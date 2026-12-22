import PE.ExpLUT.Practical.CircuitUniformDevice

/-! A closed, executable SigabaNeo.Machine for the final assembler.
Its state numbering is explicit and shared across all four stages. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Virtual (Rule)
variable {k n m r : ℕ} {S : Type}

namespace Assembler

def ops : List Op := [.start,.copy,.check,.load,.combine,.save,.guard,.emit]
theorem ops_mem (o : Op) : o ∈ ops := by cases o <;> simp [ops]

def states : List Q :=
  [.coins,.budget,.inputs,.more,.outputs] ++ ops.flatMap fun o =>
    [.address o,.left o,.right o] ++ (List.finRange 8).map (.tag o) ++
      (List.finRange 7).map (.fields o)

theorem states_mem (q : Q) : q ∈ states := by
  cases q with
  | tag k i | fields k i | address k | left k | right k =>
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨k,ops_mem k,by simp⟩
  | _ => simp [states]

@[instance_reducible] def enumeration : FinEnum Q := FinEnum.ofList states states_mem
def device : Device :=
  Device.pack enumeration.equiv Q.coins (fun q b w => tr q b (w (0 : Fin 1)))

def explicit (L : ℕ) := device.machine (clock L)

theorem state_count : device.states = 149 := by decide +kernel

theorem explicit_eq (x : List Bool) (L : ℕ) :
    (explicit L).run x = (machine L).run x :=
  Device.pack_run enumeration.equiv Q.coins (fun q b w => tr q b (w (0 : Fin 1))) (clock L) x

theorem explicit_cost (L : ℕ) : (explicit L).cost = clock L + 42912 := by
  change clock L + 6 * device.states * 3^1 * 3^0 * Machine.entryBits 1 device.states 0 = _
  rw [state_count]
  rfl

theorem explicit_run {s : Stage} {x : Image} (l : x.Realizes s) {L : ℕ}
    (h : (source x.file).length ≤ L) :
    (explicit L).run (source x.file) = PMF.pure (dump x.file).bits := by
  rw [explicit_eq,run l h]

end Assembler
end ExpLUTSaved.Uniform
