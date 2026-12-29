import PE.ExpLUT.RunStripeLowerSpec

/-! # Executing a single binary digit extraction in the scratch bank -/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit

/-- Read the source before updating the destination, so the call also works in place. -/
theorem digit_bank (rd : ReadSpec) (wr1 : WriteSpec) : DigitSpec := by
  intro D κ S p e s z x i m _ _ _ _ H hb hc hk hz hx a ha
  let u := get s κ e x
  let d : ZMod D.q := slice 1 (i.eval κ e) u.val
  let xs := ((bytes p s x.buf).toList.drop (x.idx.eval κ e)).take 1
  have hr : xs = [u.val] := rd hx
  have fits (v : ZMod D.q) : ∀ y ∈ [v.val], y < 2 ^ e "K" := by
    rw [hk]
    exact List.forall_mem_singleton.mpr (word_bound v)
  have hin : ∀ y ∈ xs, y < 2 ^ e "K" := by rw [hr]; exact fits u
  have hp : pvOf κ e ["K",1,i] = [D.K,1,i.eval κ e] := by
    simp [pvOf, Size.eval, hk]
  have meaning (cs : List Bool) :
      WideDigit.meaning (pvOf κ e ["K",1,i]) [xs] cs = [[d.val]] := by
    rw [hr, hp]
    have hv : WideDigitTM.value D.K 1 (i.eval κ e) u.val = d.val := by
      unfold d slice
      rw [pow_mul]
      exact WideDigitTM.residue (K := D.K) 1 (i.eval κ e) u
    exact congrArg (fun v => [[v]]) hv
  have run := run_call_1_1 (explutCircuit S) κ H (op := ⟨WideDigit,WideDigit.tm⟩)
    (ps := ["K",1,i]) (env := e) (r0 := x) (r := z)
    (p0 := pt "x" 1 "K") (Y := fun _ => [d.val])
    rfl rfl (ha.atRef hx) (by rw [bytes_size]; exact hx.1) hin rfl meaning
    (ha.atRef hz) (hb z.buf hz.name)
    (by intro cs; rw [bytes_size]; exact hz.1) (fun _ => fits d)
  refine ⟨_, run.trans ?_, wr1 d ha hz⟩
  have hzero : WideDigit.randAt (pvOf κ e ["K",1,i]) = 0 := rfl
  simp only [hzero, hc, LawfulFailure.pure_eq, pure_bind]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
