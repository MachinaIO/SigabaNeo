import PE.ExpLUT.Impl.TableProg

/-!
# Obliviousness of the `TableParse` machine

The program `body` branches by bit only on the public tapes `PP` or between blocks of the same
skeleton that leave `PP` alone (`condCarry`, `push`, `condSub`), and writes `PP` only from `PP`
(`obp_body`); the output moves `outp` are oblivious (`obl_outp`).
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable
open scoped Prog

namespace TableTM

theorem wf_body : body.WF := wf_of_wfB rfl
theorem wf_outp : outp.WF := wf_of_wfB rfl
theorem coinFree_body : body.CoinFree := rfl
theorem coinFree_outp : outp.CoinFree := rfl
theorem charges : prog.charges = true := rfl

theorem obl_outp : outp.Obl := by unfold outp; simp only [seqs]; oblTac

/-- An oblivious block that leaves the public tapes alone. -/
theorem obp_ofObl {p : Prog 48} (hp : p.Obl) (hc : p.CoinFree)
    (hP : ∀ t ∈ PP, p.preservesB t = true) : ObP PP p :=
  ObP.of_obl hp hc fun t ht => preserves_of_preservesB (hP t ht)

theorem paramOrBlank : ∀ i ∈ PP, ParamOrBlank TableParse i.val := by
  intro i hi
  simp only [PP, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [ParamOrBlank, TableParse]

theorem obp_body : ObP PP body := by
  unfold body degT0 degS0 main pre preA preB preS preC preP preU preZ preT preTab preR preD
    layers layerBody canonBody blockRead bitBody rd divide checkV padBody chunk emitBody
    outLayer outCanon outPad fin
  simp only [seqs]
  repeat' first
    | exact ObP.prim' (by decide)
    | apply ObP.seq
    | apply ObP.loop
    | apply ObP.ifBlank
    | (apply ObP.ifBitP _ (by decide))
    | exact obp_ofObl (by oblTac) rfl (by decide)

end TableTM

end AdvancedCryptography.ExpLUT.Arch
