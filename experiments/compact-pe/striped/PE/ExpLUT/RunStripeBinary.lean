import PE.ExpLUT.RunStripeLowerSpec

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit Cslib

/-- Both operands are read from the initial store, so the destination may alias either input. -/
theorem binary_bank (rd : ReadSpec) (wr1 : WriteSpec) : BinarySpec := by
  intro D κ S p e s z x y o c ok m _ _ _ _ H hb h0 hk hz hx hy hg hok a ha
  obtain ⟨p0, p1, hin, hout, hc0, hw0, hc1, hw1, hreq, hrand, hmean⟩ := hg
  have hp : pvOf κ e ["K"] = [D.K] := by simp [pvOf, Size.eval, hk]
  have fits (u : ZMod D.q) : ∀ w ∈ [u.val], w < 2 ^ D.K := by
    simpa only [Schoolbook.word_eq] using Schoolbook.word_lt u
  have rx := rd (s := s) hx
  have ry := rd (s := s) hy
  let v := c (get s κ e x) (get s κ e y)
  refine ⟨_, ?_, wr1 v ha hz⟩
  have hcall := run_call_2_1 (explutCircuit S) κ H (op := o) (ps := ["K"]) (env := e)
    (r0 := x) (r1 := y) (r := z) (Y := fun _ => [v.val]) hin hout
    (ha.atRef hx) (by rw [hp, hc0, bytes_size]; exact hx.1)
    (by rw [hp, hc0, hw0, rx]; exact fits _)
    (ha.atRef hy) (by rw [hp, hc1, bytes_size]; exact hy.1)
    (by rw [hp, hc1, hw1, ry]; exact fits _)
    (by rw [hp]; exact hreq _)
    (by
      rw [hp, hc0, hc1, rx, ry]
      simpa only [Schoolbook.word_eq] using hmean _ (get s κ e y) hok)
    (ha.atRef hz) (hb z.buf hz.name)
    (by intro cs; rw [List.length_singleton, bytes_size]; exact hz.1)
    (by intro cs; simpa [Size.eval, hk] using fits v)
  rw [hcall, hp, hrand, h0, LawfulFailure.pure_eq, pure_bind]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
