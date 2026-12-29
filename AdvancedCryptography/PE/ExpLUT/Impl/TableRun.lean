import PE.ExpLUT.Impl.TableLayers

/-!
# The main phase of the `TableParse` machine

`run_mainRest`: from the store after the prelude, the layers, the output layer and the verdict.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable
open scoped Prog
open TableSpec

namespace TableTM

/-- The verdict and the modes. -/
def finS (c : Cs) (m : MS) : MS :=
  { m with
    g1 := [decide (m.lc = c.zw) || m.e]
    g2 := [(decide (m.wc = []) || (decide (m.lc = c.zw) || m.e)) && !m.bad && !m.sh]
    mode := (carryOp zeroOp c.ut c.ut).2 ++ [true] }

theorem run_fin (c : Cs) (m : MS) : run fin (G c m) = G c (finS c m) := by
  simp only [fin]
  gsimp
  simp only [finS, carryOp, orOp, andNotOp, List.headD_cons]

section
variable (S b T M Wl : ℕ) (W : List Bool) (l : ℕ)

theorem m0_atP (hl : l < 2 ^ Wl) : m0 S b T Wl W l = atP W l Wl (m0 S b T Wl W l) 0 := by
  have : lcAt Wl l 0 = Component.bitsBE Wl l := by
    rw [lcAt, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hl]
  simp [atP, m0, this, lastBit]

theorem rest_m0 : Rest (m0 S b T Wl W l) :=
  ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The words at the end of the main phase. -/
def mEnd : MS :=
  finS (c0 S b T M Wl W l)
    (atP W l Wl (outOut S b W l (lay S b W l (m0 S b T Wl W l) (T - 1)) (aw S * (2 ^ aw S * (T - 1))))
      (aw S * (2 ^ aw S * (T - 1)) + 2 ^ aw S))

theorem run_mainRest (hS : 0 < S) (hl : l < 2 ^ Wl) :
    run mainRest (G (c0 S b T M Wl W l) (m0 S b T Wl W l)) =
      G (c0 S b T M Wl W l) (mEnd S b T M Wl W l) := by
  have hR : (m0 S b T Wl W l).R.length = 256 * S * (aw S + 1) := by simp [m0]
  simp only [mainRest, seqs, run_seq]
  rw [m0_atP S b T Wl W l hl, run_layers S b T M Wl W l hS hl _ (rest_m0 S b T Wl W l) rfl hR,
    run_outLayer S b T M Wl W l hS hl _ (lay_rest S b W l _ (rest_m0 S b T Wl W l) _)
      (lay_R S b W l _ hR _), run_fin]
  rfl

end

end TableTM

end AdvancedCryptography.ExpLUT.Arch
