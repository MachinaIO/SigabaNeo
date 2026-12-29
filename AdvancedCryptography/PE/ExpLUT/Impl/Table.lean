import PE.ExpLUT.RunStepShape
import PE.ExpLUT.Impl.TableTightOf
import PE.ExpLUT.Impl.TablePreS0

/-!
# `TableParse` on column primitives

The machine of `TableParse⟨S, b, T, M, Wl⟩` (`TableTM.prog`, see `TableProg`): it reads the word
block by block, layer by layer (long division of each canonical block by `S`, comparison of the
padded blocks, `2^b` emitted entries per layer), then checks the length. Every primitive sweeps
all words, so the time is `Θ(R · B + M + Wl + log S + log b + 1)` with
`R = T (P (A + 1) + 2^b (A + b + 1) + 1)` and
`B = M + Wl + T + T 2^b b + P A + 2^b + log S + log b + 1`, where `A = ⌈log₂ (256 S)⌉` and `P = 2^A`
(`TableTM.cost`).
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable

namespace TableTM

theorem implements :
    (toComponent (progM (relay TableParse prog))).Implements TableParse
      fun ps => exactTime (relay TableParse prog) (canon TableParse 48 ps) :=
  implements_prog_seq TableParse body outp wf_body wf_outp coinFree_body coinFree_outp
    paramOrBlank obp_body obl_outp (fun _ => rfl) (by simp [TableParse])
    (fun _ _ hx => run_prog_eq hx)

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = TableParse.params.length →
    exactTime prog (canon TableParse 48 ps) ≤ C * (cost.eval 0 (TableParse.env ps) + 1) ∧
      cost.eval 0 (TableParse.env ps) ≤ C * exactTime prog (canon TableParse 48 ps) :=
  tight_of (Kp := 2000) (Ku := 2000) (Kl := 9) (Km := 1)
    (fun S b T M Wl hS hT => time_pre hS hT b M Wl _ 0 List.length_replicate)
    (fun b T M Wl hT => (degS0_bounds hT b M Wl).1)
    (fun b T M Wl hT => (degS0_bounds hT b M Wl).2.1)
    (fun b T M Wl hT => (degS0_bounds hT b M Wl).2.2)

end TableTM

/-- **`TableParse` on column primitives**: a streaming parser of the table word,
`Θ(TableTM.cost)` steps. -/
def TableParse.tm : Impl TableParse :=
  progImpl TableParse TableParse.shaped TableTM.prog TableTM.cost TableTM.implements TableTM.charges TableTM.tight

end AdvancedCryptography.ExpLUT.Arch
