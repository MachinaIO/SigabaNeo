import PE.ExpLUT.RunStripeTransfers

/-! # Loading the unit coefficient into the interleaved scratch bank -/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit Cslib Dim Grid

/-- Copy the constant coefficient of the outer unit ring into the local unit slot. -/
theorem unit_stripe : UnitSpec := by
  intro D κ S a e s v σ m _ _ _ _ H hb hk hs hr hone
  have hu : FitsRef D κ a e (ptr "U") := local_fits (by decide)
  have hp : 0 < RB.one.len D κ * D.N := by simp [RB.len]
  have hflat : Schoolbook.flat D (σ .one) 0 = 1 := by
    simpa [hone, Schoolbook.coeff, D.N_pos] using Schoolbook.flat_at (σ .one) 0 D.N_pos
  have hread : ((rlist D.N D.K (RB.one.len D κ) (σ .one)).toArray.toList.drop
      ((ptr RB.one.name).idx.eval κ e)).take (Size.eval κ e 1) = [(1 : ZMod D.q).val] := by
    simpa only [List.toList_toArray, hflat, Schoolbook.word_eq] using!
      Schoolbook.read_word (σ .one) hp
  refine ⟨_, ?_, write_bank 1 hs hu⟩
  have run := run_copy (explutCircuit S) κ H (d := ptr "U") (src := ptr RB.one.name)
    (c := 1) (env := e) (hr .one) (by rw [size_rb]; exact hp)
    (hs.atRef hu) (hb _ hu.name) (by rw [bytes_size]; exact hu.1)
    (by rw [hread]; simpa [Size.eval, hk] using word_bound (1 : ZMod D.q))
  rw [hread] at run
  exact run

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
