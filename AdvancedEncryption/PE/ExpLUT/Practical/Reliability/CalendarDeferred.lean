import PE.ExpLUT.Practical.Reliability.CalendarPreflight

/-! All 118,376 ciphertext error polynomials appear in the null-output check even if their consumers are skipped. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Preflight
set_option maxRecDepth 3000

/-- Changing the output modulus after the cutoff never changes success. -/
theorem error_modulus (l : List Packet) (M N i : ℕ) :
    (Load.sampleError l M i).isSome ↔ (Load.sampleError l N i).isSome := by
  simp only [Load.sampleError,← Queued.noise_eq,Queued.noiseDraw,Batch.gaussian_eq,all,
    ← discard M,← discard N]

theorem errors_of_enc {l : List Packet} {x : Attr calendar} {b : Bool} {K : PK calendar}
    (hs : (Load.encryptStore l x b K).isSome) : errorsOK l := by
  have h := Option.isSome_iff_exists.mp hs
  obtain ⟨c,h⟩ := h
  simp only [Load.encryptStore,Load.encryptFrom,bind,Option.bind_eq_some_iff] at h
  obtain ⟨s,_,A,hA,z,hz,Y,hY,H,hH,U,hU,C,hC,_⟩ := h
  have hc (j : Fin (companions calendar)) := GeneratedKey.gather_at _ hC j
  have hu (j : Fin (calendar.ell*m calendar)) := GeneratedKey.gather_at _ hU j
  have hh (j : Fin (helpers calendar)) := GeneratedKey.gather_at _ hH j
  have hy (j : Fin (m calendar)) := GeneratedKey.gather_at _ hY j
  have ha (j : Fin calendar.mB) := GeneratedKey.gather_at _ hA j
  rw [errors_iff l calendar.q]
  intro i
  have hi := i.isLt
  obtain ⟨_,_,hb,hj,hd,_,hn⟩ := Load.var_bounds
  have he := Load.helper_count
  by_cases h : i.val < 295
  · exact (error_modulus _ _ calendar.Q _).mpr (Option.isSome_iff_exists.mpr
      ⟨_,ha ⟨i.val,by omega⟩⟩)
  by_cases h₀ : i.val = 295
  · rw [h₀,← hb]
    exact Option.isSome_iff_exists.mpr ⟨_,hz⟩
  by_cases h₁ : i.val < 356
  · have e := hy ⟨i.val-296,by omega⟩
    dsimp only at e
    rw [show calendar.mB+1+(i.val-296) = i.val by omega] at e
    exact Option.isSome_iff_exists.mpr ⟨_,e⟩
  by_cases h₂ : i.val < 3056
  · have e := hh ⟨i.val-356,by omega⟩
    dsimp only at e
    rw [show calendar.mB+1+m calendar+(i.val-356) = i.val by omega] at e
    exact Option.isSome_iff_exists.mpr ⟨_,e⟩
  by_cases h₃ : i.val < 3176
  · have e := hu ⟨i.val-3056,by rw [hd,hj]; omega⟩
    dsimp only at e
    rw [show calendar.mB+1+m calendar+helpers calendar+(i.val-3056) = i.val by omega] at e
    exact Option.isSome_iff_exists.mpr ⟨_,e⟩
  have e := hc ⟨i.val-3176,by omega⟩
  dsimp only at e
  have ht : calendar.ell*m calendar = 120 := rfl
  rw [show calendar.mB+1+m calendar+helpers calendar+calendar.ell*m calendar+(i.val-3176) =
    i.val by omega] at e
  exact (error_modulus _ _ calendar.Q _).mpr (Option.isSome_iff_exists.mpr ⟨_,e⟩)

#print axioms errors_of_enc
end Preflight

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
