import SigabaNeoStd.Circuit.RingOps.Impl.LutProg

/-!
# The time of the `LutCoefs` program depends only on public words

The private tapes hold the table `L`, the mode and every word computed from them; every other
tape is public (its words depend on the parameters only). Every bit branch on a private tape
chooses between programs of the same skeleton that write private tapes only.
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic

/-- The private tapes. -/
def privT : Finset (Fin 68) :=
  {tL, tMd, tEw, tAw, tAn, tV, tD1, tD2, tP, tDk, tDs, tBt, tQ, tTE, tTA, tEH, tAH, tLc, tFx}

/-- The public tapes. -/
def pubP : Finset (Fin 68) := Finset.univ \ privT

/-- `ObP` for a program whose bit branches on private tapes are oblivious and write private
tapes only. -/
macro "obp_lut" : tactic => `(tactic| (repeat' first
  | exact ObP.prim' (by decide)
  | apply ObP.seq
  | apply ObP.loop
  | apply ObP.ifBlank
  | (apply ObP.ifBitP _ (by decide))
  | (refine ObP.ifBitX _ ?_ ?_ (by
      exact crossOK_of_obl (by repeat' constructor) (by repeat' constructor) (by rfl) (by rfl)
        (by rfl) (fun t _ => preserves_of_preservesB (by revert t; decide))
        (fun t _ => preserves_of_preservesB (by revert t; decide))))))

theorem obp_setup : ObP pubP setup := by
  unfold setup setU setW setZ
  obp_lut

theorem obp_table : ObP pubP table := by
  unfold table eBody bitStep
  obp_lut

theorem obp_mainLoop : ObP pubP mainLoop := by
  unfold mainLoop jBody jPre jPost tBody iBody iLoad iV iAdd iHalf iOff iClr condAdd
  obp_lut

theorem obp_fin : ObP pubP fin := by
  unfold fin
  obp_lut

theorem obp_prog : ObP pubP prog := by
  unfold prog
  simp only [seqs]
  exact .seq obp_setup (.seq obp_table (.seq (ObP.prim' (by decide)) (.seq (ObP.prim' (by decide)) (.seq obp_mainLoop obp_fin))))

end SigabaNeo.Circuit.RingOps.LutTM
