import ExpLUT.FlowFactorEntry

/-! Entry through exit for all physical lanes of the two dense factorizations. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

def laneFile (i : Nat) : File
  | 0 => 32
  | 1 => 0
  | 2 => i
  | _ => 0

theorem factor_start (f : Factor) (port : Contract) (args : port.arg = f.port.arg) (i fuel : Nat) (hi : i < 32)
    (hb : 12 ≤ fuel)
    (run : ∀ y, y 0 = 32 → y 1 = 0 → y 2 = i → y 6 = stack →
       y 7 = f.base → y 11 = i → i < 16 → Safe (factorGraph f.wide) port 11 y 0 (fuel-11)) :
    Safe (factorGraph f.wide) port 0 (laneFile i) 0 fuel := by
  fcput 786432
  · rfl
  refine Safe.arg (v:=f.base) rfl (by rw [args]; rfl) (by fpay) ?_
  refine Safe.arg (v:=16) rfl (by rw [args]; rfl) (by fpay) ?_
  fcput 786432
  · rfl
  fcput f.base
  · rfl
  fcput 32
  · rfl
  fcput 0
  · rfl
  fcput i
  · rfl
  fcput i
  · simp [value,put,AluOp.apply]; omega
  by_cases h : i < 16
  · fcput 0
    · finfer
    fcno
    refine run _ rfl rfl rfl rfl rfl rfl h
  · fcput 1
    · finfer
    fcyes
    exact Safe.stop rfl (by fpay)

theorem factor_guard (f : Factor) (i fuel : Nat) (hi : i < 32)
    (hb : 12 ≤ fuel)
    (run : ∀ y, y 0 = 32 → y 1 = 0 → y 2 = i → y 6 = stack →
       y 7 = f.base → y 11 = i → i < 16 → f.cost 11 y 0 (fuel-11)) :
    f.cost 0 (laneFile i) 0 fuel := by
  exact factor_start f f.port rfl i fuel hi hb run

/-- Padded threads can only read the launch arguments. -/
def Factor.inactive (f : Factor) : Contract where
  arg := f.port.arg
  read := fun _ _ _ _ _ => False
  write := fun _ _ _ _ _ _ => False

theorem factor_inactive (f : Factor) (i fuel : Nat) (lo : 16 ≤ i) (hi : i < 32)
    (hb : 12 ≤ fuel) : Safe (factorGraph f.wide) f.inactive 0 (laneFile i) 0 fuel := by
  refine factor_start f f.inactive rfl i fuel hi hb ?_
  intros
  omega

theorem factor_enter (f : Factor) (x : File) (fuel : Nat)
    (h0 : x 0 = 32) (h1 : x 1 = 0) (h2 : x 2 = f.slot) (h6 : x 6 = stack)
    (h7 : x 7 = f.base) (h11 : x 11 = f.slot)
    (hb : 2400000000 ≤ fuel) : f.cost 11 x 0 fuel := by
  have count := f.extent
  have trap := f.traps_bound
  have slot := f.active
  unfold Factor.cost
  fcput (f.slot * frect f.wide)
  · fcindex
  fcput (2*f.slot)
  · simp only [List.map,value,put,show (11 : Reg) ≠ 13 by decide,ite_false,h11]
    exact factor_mul_wide _ _ (by omega) (by decide)
  fcput (((2*f.slot) ||| 1) % 2^64)
  · rfl
  fcput 0
  · rfl
  refine factor_entries f _ 0 0 (frect f.wide-1) _ ?_ ?_ (by omega) (by fcbudget)
  · exact ⟨by simp [put,h0],by simp [put,h1],by simp [put,h2],by simp [put,h6],
      by simp [put,h7],by simp [put]⟩
  · simp [put]

/-- Both compiled widths have the same conservative per-lane bound.
    The bound charges full PTX steps, including silent instructions. -/
theorem factor_control (f : Factor) (fuel : Nat) (hb : 2400000011 ≤ fuel) :
    f.cost 0 (laneFile f.slot) 0 fuel := by
  refine factor_guard f _ _ (Nat.lt_trans f.active (by decide)) (by omega) ?_
  intro y h0 h1 h2 h6 h7 h11 _
  exact factor_enter f y _ h0 h1 h2 h6 h7 h11 (by omega)

theorem factor_padded (f : Factor) (i fuel : Nat) (lo : 16 ≤ i) (hi : i < 32)
    (hb : 12 ≤ fuel) : f.cost 0 (laneFile i) 0 fuel := by
  refine factor_guard f _ _ hi hb ?_
  intros
  omega

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_start
#print axioms Flow.factor_guard
#print axioms Flow.factor_inactive
#print axioms Flow.factor_enter
#print axioms Flow.factor_control
#print axioms Flow.factor_padded
end ExpLUT
