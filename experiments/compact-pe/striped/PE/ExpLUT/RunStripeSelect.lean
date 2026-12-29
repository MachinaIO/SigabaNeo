import PE.ExpLUT.RunStripeLowerSpec

/-! # Lowering a scratch-bank selection to circuit execution -/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit

/-- Read the control and the chosen source from the original store, then write
the selected word. The destination may alias either read. -/
theorem select_bank (rd : ReadSpec) (wr1 : WriteSpec) : SelectSpec := by
  intro D κ S p e s z c x y m _ _ _ _ H hb hk hz hc hx hy a ha
  have read {r : Ref} (hr : FitsRef D κ p e r) :
      (readRef κ a e r 1 : m (List ℕ)) = pure [(get s κ e r).val] := by
    rw [readRef_eq κ (env := e) (c := 1) (ha.atRef hr) (by rw [bytes_size]; exact hr.1),
      rd (s := s) hr]
  let v := if get s κ e c = 0 then get s κ e y else get s κ e x
  have selected :
      (readRef κ a e (if [(get s κ e c).val].headD 0 ≠ 0 then x else y) 1 : m (List ℕ)) =
        pure [v.val] := by
    simp only [v, List.headD_cons, ne_eq, ZMod.val_eq_zero, ite_not]
    split
    · exact read hy
    · exact read hx
  refine ⟨_, ?_, wr1 v ha hz⟩
  simp only [Node.run, read hc, LawfulFailure.pure_eq, pure_bind, selected]
  rw [writeRef_eq (explutCircuit S) κ (ha.atRef hz) (hb z.buf hz.name), LawfulFailure.pure_eq]
  · rw [bytes_size, List.length_singleton]
    exact hz.1
  · change ∀ w ∈ [v.val], w < 2 ^ e "K"
    simpa only [hk, List.mem_singleton, forall_eq] using word_bound v

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
