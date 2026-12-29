import PE.ExpLUT.RunStripeLowerSpec

/-! # Scalar reads and writes in the interleaved scratch bank -/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit Dim

theorem read_bank : ReadSpec := by
  intro D κ p e s r hr
  have hi : r.idx.eval κ e < (bytes p s r.buf).toList.length := by
    rw [Array.length_toList, bytes_size]
    exact hr.1
  rw [List.drop_eq_getElem_cons hi]
  simp [bytes, get]

namespace StripeScalar

private theorem wr_put {D : Dims} (p : Plan) (s : Bank D) (b : String) (i : ℕ)
    (x : ZMod D.q) (hi : i < (bytes p s b).size) :
    wr (bytes p s b) i [x.val] = bytes p (put s b i x) b := by
  unfold wr
  rw [← write_array' _ _ _ hi]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.add_zero,
    Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_left hi]
  apply Array.ext
  · simp
  intro j hj hj'
  by_cases h : j = i
  · subst j
    simp [bytes, put]
  · simp [Array.getElem_set, bytes, put, h, Ne.symm h]

end StripeScalar

theorem write_bank : WriteSpec := by
  intro D κ p e s a r x ha hr
  constructor
  · intro b hb
    by_cases h : b = r.buf
    · subst b
      rw [lookup_put_self' _ _ _ (by rw [ha.atRef hr]; rfl)]
      exact congrArg some (StripeScalar.wr_put p s r.buf (r.idx.eval κ e) x
        (by rw [bytes_size]; exact hr.1))
    · rw [lookup_put_ne' _ _ _ _ h, ha b hb]
      simp [bytes, set, put, h]
  · intro b hb
    exact lookup_put_ne' _ _ _ _ (fun h => hb (h.symm ▸ hr.name))

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
