import PE.ExpLUT.RunStripeScalar
import PE.ExpLUT.RunStripeCopy
import PE.ExpLUT.RunStripeBinary
import PE.ExpLUT.RunStripeDigit
import PE.ExpLUT.RunStripeSelect
import PE.ExpLUT.RunStripePoint
import PE.ExpLUT.RunStripeLower

/-! # Circuit execution of all the pointwise products -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

variable {D : Dims} {κ S : ℕ} {p a : Plan} {e : Env} {s : Bank D}
  {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
  {H : Handler m} {x y : Mem D}

theorem execute (hb : BuffersOK S) (hH : H.coins 0 = pure [])
    (hp : Params D a e) (hn : e "n" = p.M)
    (hc : Slots.count.eval κ e = p.T) (harea : p.T*p.P = 8*D.N)
    (hu : s "U" 0 = 1) (hx : GridHas p (s "PX") 0 (forward p x))
    (hy : GridHas p (s "PY") 0 (forward p y)) :
    ∃ t, Realizes S κ H a e Slots.point s t ∧ GridHas p (t "PZ") 0 (nested D p a x y) := by
  obtain ⟨t,r,h⟩ := run_point (κ := κ) hp hn hc harea hu hx hy
  exact ⟨t,lower_runs copy_bank (binary_bank read_bank write_bank) (digit_bank read_bank write_bank)
    (select_bank read_bank write_bank) hb hH r hp.k point_width,h⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
